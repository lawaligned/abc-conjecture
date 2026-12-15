import Arithmetic.ExplicitBounds.Curves.RenameEqMemWtLEDefFieldOneAbbrevDivAnd
import Arithmetic.ExplicitBounds.Curves.PderivOneEqPderivOne
import Arithmetic.ExplicitBounds.Curves.DerivativeCoeffEqZero
import Arithmetic.ExplicitBounds.WeightOneEqZeroAddOne

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial

section Level
variable {K : Type} [Field K]

private theorem rename_isWeightedHomogeneous {σ τ R M : Type} [CommRing R] [AddCommMonoid M]
    {w : τ → M} {f : σ → τ} {φ : MvPolynomial σ R} {m : M}
    (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra h6
  refine hd (MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => ?_)
  by_contra hu0
  exact h6 (by rw [← hu, weight_mapDomain_eq_eq]; exact h hu0)

private theorem isWeightedHomogeneous_eq_gt_eqZero {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (oneDefEqZero a j : ℤ)) e) :
    (fn146 K h).IsWeightedHomogeneous (fun v => (eqZeroOneMulOne a p v : ℤ)) e := by
  have hw : (fun v => (eqZeroOneMulOne a p v : ℤ)) ∘ (fun j : Fin 3 => (j, (0 : Fin 2))) =
      fun j => (oneDefEqZero a j : ℤ) := by
    funext j
    simp [eqZeroOneMulOne]
  exact rename_isWeightedHomogeneous (hw ▸ hh)

private theorem pderiv_zero_fin_eq (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (fn146 K h) =
      fn146 K (MvPolynomial.pderiv i h) := by
  unfold fn146
  exact MvPolynomial.pderiv_rename (f := fun j : Fin 3 => (j, (0 : Fin 2)))
    (fun _ _ e => congrArg Prod.fst e) i h

private theorem pderiv_one_fin_eq (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (fn146 K h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [fn146]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf => simp [fn146, Derivation.leibniz, hf, MvPolynomial.pderiv_X] at hf ⊢

private theorem pderivOne_eq_pderiv_one2 (p : ℕ) (h : MvPolynomial (Fin 3) K) :
    pderivOneFin p K (fn146 K h) = fn146 K (MvPolynomial.pderiv 1 h) := by
  rw [pderivOne_eq_pderiv_one, pderiv_zero_fin_eq, pderiv_one_fin_eq, mul_zero, sub_zero]

private theorem pderivOne_sum_pderiv_pow (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (h6 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1)
      - f ^ (p - 1) * MvPolynomial.pderiv j f) :
    pderivOneFin p K (∑ j, fn146 K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) +
      fn146 K C0) = -(fn146 K f ^ (p - 1) * pderivOneFin p K (fn146 K f)) := by
  have x2 (u : mvPolynomialFinDefEqGtCommRing K) (v) : MvPolynomial.pderiv v (u ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [pderivOne_eq_pderiv_one2, pderivOne_eq_pderiv_one]
  simp only [map_add, Derivation.leibniz, pderiv_zero_fin_eq, pderiv_one_fin_eq, h6,
    map_pow, MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, x2]
  simp [fn146]
  ring

end Level

section Point
variable {K : Type} [Field K]

theorem derivative_coeff_eq_zero2 {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]}
    (hG : Arithmetic2.D.Covec a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 :=
  derivative_coeff_eq_zero hG hi

private theorem eval_eq_pow_mul {φ : Arithmetic2.D.mvPolynomialFinSection K} {n : ℕ} (hφ : φ.IsHomogeneous n)
    {x0 : K} (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n :=
    (weight_one_eq_zero_add_one d).symm.trans <| hφ <| MvPolynomial.mem_support_iff.1 hd
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

private theorem eval₂_eval_pow_mul {H : (Arithmetic2.D.mvPolynomialFinSection K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K}
    (hx : x0 ≠ 0) (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (mem_support_iff.1 hi)
  rw [eval_eq_pow_mul hh hx, ← Nat.sub_add_cancel hle, pow_add, mul_pow, ← pow_mul,
    Nat.add_sub_cancel]
  ring

private theorem evalRingHom_comp_aeval_one (t0 : K) :
    (evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] :=
  MvPolynomial.ringHom_ext (fun c => by simp) fun i => by fin_cases i <;> simp

theorem aevalOne_eval_eq_eval2 (Δ : Arithmetic2.D.mvPolynomialFinSection K) (t0 : K) : (aevalOneDefEqMap Δ).eval t0
    = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (evalRingHom_comp_aeval_one t0) Δ

private theorem evalDef_aevalOne_eq_eval₂ (H : (Arithmetic2.D.mvPolynomialFinSection K)[X]) (t0 s0 : K) :
    evalDefEq (aevalOne H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [evalDefEq, aevalOne, eval_map, ← coe_evalRingHom, hom_eval₂, evalRingHom_comp_aeval_one,
    coe_evalRingHom, eval_C]

private theorem eval_eq_eval₂_eval (ξ : Fin 3 × Fin 2 → K) (H : (Arithmetic2.D.mvPolynomialFinSection K)[X]) :
    MvPolynomial.eval ξ (fn146 K (fn53 H)) =
      H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [fn146, MvPolynomial.eval_rename, fn53, hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.eval_rename]
    rw [show (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2] = ![ξ (0, 0), ξ (2, 0)]
      from funext fun i => by fin_cases i <;> rfl]
  · simp

private theorem pderiv_one_fin_rename (c : Arithmetic2.D.mvPolynomialFinSection K) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X]

private theorem pderiv_one_fin_eq2 (H : (Arithmetic2.D.mvPolynomialFinSection K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (fn53 H) = fn53 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [fn53, eval₂_add, map_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [fn53, fn53, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pderiv_one_fin_rename, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring

end Point

theorem pderivOne_eval₂MapEqGt_one_eq {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N : ℕ}
    {fn299 : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K} {b : K[X][X]}
    (hL : MonicNatExistsLam p K a N fn299 C0)
    (hw : (fn53 fn299).IsWeightedHomogeneous (oneDefEqZero a) (a * N))
    (hA : One_leOneLe p a N (aevalOne (fn299.map (MvPolynomial.map field10))) b
      (aevalOneDef C0)
      (aevalOneDefEqMap (Arithmetic2.D.eq52 (fn299.map (MvPolynomial.map field10)) (derivative
        (fn299.map (MvPolynomial.map field10))))))
    (hΔ : (Arithmetic2.D.eq52 (fn299.map (MvPolynomial.map field10)) (derivative (fn299.map
      (MvPolynomial.map field10)))).IsHomogeneous (a * N * (N - 1)))
    (ξ : Fin 3 × Fin 2 → K) :
    pderivOneFin p K (eval₂MapEqGt p K fn299 1) = -(fn146 K (fn53 (fn299.map
      (MvPolynomial.map field10))) ^ (p - 1) *
      pderivOneFin p K (fn146 K (fn53 (fn299.map (MvPolynomial.map field10))))) ∧
    (pderivOneFin p K (fn146 K (fn53 (fn299.map
      (MvPolynomial.map field10))))).IsWeightedHomogeneous
      (eqZeroOneMulOne a p) (a * (N - 1)) ∧
    (fn146 K (fn53 (fn299.map
      (MvPolynomial.map field10)))).IsWeightedHomogeneous (eqZeroOneMulOne a p) (a * N) ∧
    (eval₂MapEqGt p K fn299 1).IsWeightedHomogeneous (eqZeroOneMulOne a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (fn146 K (fn53 (fn299.map
      (MvPolynomial.map field10)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (Arithmetic2.D.eq52 (fn299.map
        (MvPolynomial.map field10)) (derivative (fn299.map (MvPolynomial.map field10))))
          ≠ 0 →
      evalDefEq (aevalOne (fn299.map (MvPolynomial.map field10))) (ξ (2, 0) / ξ (0, 0)) (ξ
        (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (aevalOneDefEqMap (Arithmetic2.D.eq52 (fn299.map (MvPolynomial.map field10)) (derivative
        (fn299.map (MvPolynomial.map field10))))).eval (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (pderivOneFin p K (fn146 K (fn53 (fn299.map
        (MvPolynomial.map field10))))) ≠ 0) := by
  set G := fn299.map (MvPolynomial.map field10)
  obtain ⟨_, _, _, hD⟩ := hL.existsLamMvPolynomial
  have hN : 1 ≤ N := by have := hD.two_le; omega
  have hG := hD.covec
  have h6 := map_eq_map4 (field10 (p := p) (K := K)) fn299
  have hf : (MvPolynomial.map field10 (fn53 fn299)).IsWeightedHomogeneous
      (fun j => (oneDefEqZero a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (isWeightedHomogeneous_eq_gt_iff _ _ _).2 fun d hd => hw ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have h8 : eval₂MapEqGt p K fn299 1 = ∑ j, fn146 K (MvPolynomial.pderiv j
      (MvPolynomial.map field10 (fn53 fn299)) ^ p) * MvPolynomial.X (j, 1) +
      fn146 K C0 := hL.eval₂MapEqGt2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← h6, h8]
    exact pderivOne_sum_pderiv_pow p _ C0 hL.pderivEq
  · rw [← h6, pderivOne_eq_pderiv_one2, ← isWeightedHomogeneous_eq_gt_iff]
    convert isWeightedHomogeneous_eq_gt_eqZero (p := p) (pderiv_isWeightedHomogeneous_sub hf 1) using 1
    simp [oneDefEqZero, Nat.cast_sub hN]
    ring
  · rw [← h6, ← isWeightedHomogeneous_eq_gt_iff]
    exact isWeightedHomogeneous_eq_gt_eqZero hf
  · rw [h8, ← isWeightedHomogeneous_eq_gt_iff]
    refine (sum_mem_isWeightedHomogeneous _ _ fun j _ => ?_).add
      (isWeightedHomogeneous_eq_gt_eqZero ((isWeightedHomogeneous_eq_gt_iff _ _ _).2
        hL.isWeightedHomogeneous))
    convert (isWeightedHomogeneous_eq_gt_eqZero (p := p)
      ((pderiv_isWeightedHomogeneous_sub hf j).pow p)).mul
      (MvPolynomial.isWeightedHomogeneous_X K (fun v => (eqZeroOneMulOne a p v : ℤ)) (j, 1))
      using 1
    simp [eqZeroOneMulOne]
    ring
  · intro h0 hx h9
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have h10 : ∀ i, G.coeff i ≠ 0 → (G.coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have upperEndToNNRealDefToNNGe : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      exact ⟨Nat.mul_sub a N i ▸ hG.hom i upperEndToNNRealDefToNNGe, Nat.mul_le_mul_left a upperEndToNNRealDefToNNGe⟩
    have h11 : ∀ i, (derivative G).coeff i ≠ 0 →
        ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧ a * i ≤ a * (N - 1) :=
      fun i hi => ⟨derivative_coeff_isHomogeneous_mul hG i,
        not_lt.1 fun h => hi (derivative_coeff_eq_zero hG h)⟩
    have hat : evalDefEq (aevalOne G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [eval_eq_eval₂_eval, hy, eval₂_eval_pow_mul h10 hx] at h0
      rw [evalDef_aevalOne_eq_eval₂]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (aevalOneDefEqMap (Arithmetic2.D.eq52 G (derivative G))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [aevalOne_eval_eq_eval2]
      rw [eval_eq_pow_mul hΔ hx] at h9
      exact right_ne_zero_of_mul h9
    refine ⟨hat, hd, ?_⟩
    rw [pderivOne_eq_pderiv_one2, pderiv_one_fin_eq2, eval_eq_eval₂_eval, hy,
      eval₂_eval_pow_mul h11 hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← evalDef_aevalOne_eq_eval₂, aevalOne, ← derivative_map, ← aevalOne]
    obtain ⟨q, hq⟩ := hA.dvdSubMul
    have hE := congrArg (fun u : K[X][X] => evalDefEq u (ξ (2, 0) / ξ (0, 0))
      (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [evalDefEq, eval_sub, eval_mul, eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end ExplicitBounds2.Curves
