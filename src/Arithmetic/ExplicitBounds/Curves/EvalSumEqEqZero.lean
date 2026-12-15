import Arithmetic.ExplicitBounds.Curves.AevalOneDefEqMap
import Arithmetic.ExplicitBounds.Curves.MapAlgebraMapAbbrev

noncomputable section

namespace ExplicitBounds2.Curves

open Polynomial CoreLib Arithmetic2 Arithmetic2.D CoreLib.JetTheory.Jet

section
variable {K : Type} [Field K]

theorem eq116 [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') :
    F = F' := by
  refine mul_left_cancel₀ (MvPolynomial.X_ne_zero i) (MvPolynomial.funext fun ξ => ?_)
  by_cases hξ : ξ i = 0
  · simp [hξ]
  · simp [h ξ hξ]

private theorem eval_eq_gt_pow_mul_eq_pow {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ n := by
    rw [← hF (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.prod,
      Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem eval_sumEq_eq_zero {a e : ℕ} {u : K[X][X]} (hu : CoeffNeZero a e u) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (sumEqGtSumEq a e u) =
      ξ (0, 0) ^ e * evalDefEq u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [evalDefEq, eval_eq_sum (p := u), sum_def, eval_finsetSum, sumEqGtSumEq, sum_def, map_sum,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_def, map_sum, eval_mul, eval_pow, eval_C, eval_eq_sum (p := u.coeff i), sum_def,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have := pow_ne_zero j h0
  have := pow_ne_zero (a * i) h0
  field_simp

theorem sumEq_isWeightedHomogeneous_eqZero {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : CoeffNeZero a e u) :
    (sumEqGtSumEq a e u).IsWeightedHomogeneous (eqZeroOneMulOne a p) e := by
  rw [sumEqGtSumEq, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  have hX (v : Fin 3 × Fin 2) (k : ℕ) :=
    (MvPolynomial.isWeightedHomogeneous_X K (eqZeroOneMulOne a p) v).pow k
  convert (((MvPolynomial.isWeightedHomogeneous_C (eqZeroOneMulOne a p) ((u.coeff i).coeff j)).mul
    (hX (0, 0) (e - j - a * i))).mul (hX (2, 0) j)).mul (hX (1, 0) i) using 1
  simp only [eqZeroOneMulOne, oneDefEqZero]
  simp
  have := Nat.mul_comm i a
  omega

theorem zero_fin_zero_fin {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : CoeffNeZero a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : mvPolynomialFinDefEqGtCommRing K) ^ m ∣ sumEqGtSumEq a e u := by
  rw [sumEqGtSumEq, sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  exact ((Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _).mul_right _).mul_right _

private theorem evalDef_aevalOne_eq_eval (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    evalDefEq (aevalOneDef F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [aevalOneDef, evalDefEq]
  | add f g hf hg => simp only [aevalOneDef, map_add, evalDefEq, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [aevalOneDef, map_mul, evalDefEq, eval_mul, MvPolynomial.aeval_X,
        MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem aevalOne_eval_eq_eval (c : mvPolynomialFinSection K) (t0 : K) :
    (aevalOneDefEqMap c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [aevalOneDefEqMap]
  | add f g hf hg => simp only [aevalOneDefEqMap, map_add, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [aevalOneDefEqMap, map_mul, eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem aevalOne_pderiv_one_eq_derivative_aevalOne (c : mvPolynomialFinSection K) : aevalOneDefEqMap (MvPolynomial.pderiv 1 c) = derivative
    (aevalOneDefEqMap c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [aevalOneDefEqMap]
  | add f g hf hg => simp only [aevalOneDefEqMap, map_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [aevalOneDefEqMap, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul,
      smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
      ring

private theorem sumEq_coeff_eq_derivative2 (u : K[X][X]) (n : ℕ) : (sumEqGtMonomialDerivative u).coeff n = derivative (u.coeff n) := by
  rw [sumEqGtMonomialDerivative, sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem varWt_coeff_eq_pderiv (i : Fin 2) (G : (mvPolynomialFinSection K)[X]) (n : ℕ) :
    (varWt i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [Arithmetic2.D.varWt, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem aevalOne_varWt_one_eq_sumEq_aevalOne (G : (mvPolynomialFinSection K)[X]) : Curves.aevalOne (varWt 1 G) = sumEqGtMonomialDerivative (Curves.aevalOne G) := by
  ext1 n
  rw [sumEq_coeff_eq_derivative2, Curves.aevalOne, Curves.aevalOne, coeff_map, coeff_map,
      varWt_coeff_eq_pderiv]
  exact aevalOne_pderiv_one_eq_derivative_aevalOne _

theorem aevalOne_derivative_eq_derivative (G : (mvPolynomialFinSection K)[X]) : Curves.aevalOne (derivative G) = derivative
    (Curves.aevalOne G) :=
  (derivative_map G _).symm

private theorem rename_isWeightedHomogeneous {a d : ℕ} {c : mvPolynomialFinSection K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (oneDefEqZero a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hc (MvPolynomial.mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun (i : Fin 3) (k : ℕ) => k • oneDefEqZero a i)
      (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [oneDefEqZero]

def CoeffIsHomogeneousSub (a w : ℕ) (H : (mvPolynomialFinSection K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

private theorem CoeffIsHomogeneousSub.mul_le15 {a w : ℕ} {H : (mvPolynomialFinSection K)[X]} (hH : CoeffIsHomogeneousSub a w H)
    {i : ℕ} (hi : i ∈ H.support) : a * i ≤ w :=
  not_lt.mp fun h => mem_support_iff.mp hi (hH.2 i h)

theorem isWeightedHomogeneous_oneDef {a w : ℕ} {H : (mvPolynomialFinSection K)[X]} (hH : CoeffIsHomogeneousSub a w H) :
    (fn53 H).IsWeightedHomogeneous (oneDefEqZero a) w := by
  rw [fn53, eval₂_eq_sum, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle := hH.mul_le15 hi
  convert (rename_isWeightedHomogeneous (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (oneDefEqZero a) (1 : Fin 3)).pow i) using 1
  simp [oneDefEqZero]
  have := Nat.mul_comm i a
  omega

theorem eval_eq_zero_pow_mul_evalDef_aevalOne {a w : ℕ} {H : (mvPolynomialFinSection K)[X]} (hH : CoeffIsHomogeneousSub a w H)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (fn146 K (fn53 H)) =
      ξ (0, 0) ^ w * evalDefEq (Curves.aevalOne H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  rw [fn146, MvPolynomial.eval_rename, fn53, hom_eval₂, eval₂_eq_sum, sum_def,
      evalDefEq, Curves.aevalOne,
    eval_map, eval₂_eq_sum, sum_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle := hH.mul_le15 hi
  have h6 : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have h8 := eval_eq_gt_pow_mul_eq_pow (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [h6] at h8
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := aevalOne_eval_eq_eval (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [aevalOneDefEqMap] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, eval_mul, eval_pow, eval_C] at *
  rw [hcomp, h8, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have := pow_ne_zero (a * i) h0
  field_simp

theorem CoeffIsHomogeneousSub.derivative2 {a w : ℕ} {H : (mvPolynomialFinSection K)[X]} (hH : CoeffIsHomogeneousSub a w H) :
    CoeffIsHomogeneousSub a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem CoeffIsHomogeneousSub.coeffIs_sub_one_varWt {a w : ℕ} {H : (mvPolynomialFinSection K)[X]} (hH : CoeffIsHomogeneousSub a w H) :
    CoeffIsHomogeneousSub a (w - 1) (varWt 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [varWt_coeff_eq_pderiv, show w - 1 - a * i = w - a * i - 1 by omega]
    exact (hH.1 i).pderiv
  · rw [varWt_coeff_eq_pderiv]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by simpa [show w - a * i = 0 by omega] using hH.1 i
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc),
          MvPolynomial.pderiv_C]

private theorem add_eq_add5 (G H : (mvPolynomialFinSection K)[X]) : fn53 (G + H) = fn53 G +
    fn53 H :=
  eval₂_add _ _

theorem pderiv_one_fin_eq_derivative (H : (mvPolynomialFinSection K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (fn53 H) = fn53 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, add_eq_add5, add_eq_add5, map_add, hp, hq]
  | monomial n c =>
    have hr : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C k => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f j hf =>
        rw [map_mul, Derivation.leibniz, hf, MvPolynomial.rename_X]
        fin_cases j <;> simp [MvPolynomial.pderiv_X]
    simp only [fn53, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
    ring

theorem pderiv_fin_eq_varWt (H : (mvPolynomialFinSection K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (fn53 H) = fn53 (varWt 1 H) := by
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    have h8 : varWt 1 (p + q) = varWt 1 p + varWt 1 q := by
      ext1 n
      simp only [varWt_coeff_eq_pderiv, coeff_add, map_add]
    rw [h8, add_eq_add5, add_eq_add5, map_add, hp, hq]
  | monomial n c =>
    have h9 : varWt 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := by
      ext1 m
      rw [varWt_coeff_eq_pderiv, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hr
    rw [h9]
    simp only [fn53, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp
    ring

theorem map_eq_map7 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (fn53 G) = fn53 (G.map (MvPolynomial.map f)) := by
  rw [fn53, fn53, hom_eval₂, eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem zero_pow_mul_sum {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (oneDefEqZero a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, fn146 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + fn146 K C0) -
      fn146 K (MvPolynomial.pderiv 1 W) ^ p * zeroPowMulOneSub p a - fn146 K (MvPolynomial.pderiv 2
          W) ^ p * zeroPowMul p -
      MvPolynomial.X (0, 0) ^ p * fn146 K C0 = (e : mvPolynomialFinDefEqGtCommRing K) * MvPolynomial.X (0, 1) *
          fn146 K W ^ p := by
  have x2 (n : ℕ) : (n : mvPolynomialFinDefEqGtCommRing K) ^ p = n := by rw [← frobenius_def, map_natCast]
  have hE := congrArg (fn146 K) hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, oneDefEqZero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, nsmul_eq_mul, map_add,
    map_mul, map_natCast, fn146, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, x2] at hP
  simp only [map_pow, Fin.sum_univ_three, zeroPowMulOneSub, zeroPowMul, fn146]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem evalDef_sub_eq_evalDef (u v : K[X][X]) (t0 s0 : K) :
    evalDefEq (u - v) t0 s0 = evalDefEq u t0 s0 - evalDefEq v t0 s0 := by
  simp [evalDefEq]

theorem evalDef_mul_eq_evalDef (u v : K[X][X]) (t0 s0 : K) :
    evalDefEq (u * v) t0 s0 = evalDefEq u t0 s0 * evalDefEq v t0 s0 := by
  simp [evalDefEq]

theorem evalDef_pow_eq_evalDef (u : K[X][X]) (n : ℕ) (t0 s0 : K) : evalDefEq (u ^ n) t0 s0 = evalDefEq u t0 s0 ^
    n := by
  simp [evalDefEq]

theorem eq238 (h : K[X]) (t0 s0 : K) : evalDefEq (C h) t0 s0 = h.eval t0 := by
  simp [evalDefEq]

theorem eval_eq_zero_pow {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (oneDefEqZero a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (fn146 K F) =
      ξ (0, 0) ^ e * evalDefEq (aevalOneDef F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have h6 : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ oneDefEqZero a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [oneDefEqZero, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [evalDef_aevalOne_eq_eval, fn146, MvPolynomial.eval_rename, h6, eval_eq_gt_pow_mul_eq_pow hF]

theorem eval_rename_zero_fin {d : ℕ} {r : mvPolynomialFinSection K} (hr : r.IsHomogeneous d)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (fn146 K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (aevalOneDefEqMap r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have h6 : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [fn146, MvPolynomial.eval_rename, MvPolynomial.eval_rename, aevalOne_eval_eq_eval, h6,
      eval_eq_gt_pow_mul_eq_pow hr]

end

end ExplicitBounds2.Curves
