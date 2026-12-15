import Arithmetic.ExplicitBounds.Curves.SumMemRange
import Arithmetic.ExplicitBounds.Curves.IsHomogeneousMul
import Arithmetic.ExplicitBounds.Curves.CoeffNeAddMulPow
import Arithmetic.ExplicitBounds.Curves.LeftMulMatrixPowerBasisBasisCoeff

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial

variable {K : Type} [Field K]

theorem sumEq_coeff_eq_derivative_coeff (u : K[X][X]) (i : ℕ) : (sumEqGtMonomialDerivative u).coeff i = derivative (u.coeff i) := by
  simp only [sumEqGtMonomialDerivative, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem sumEq_add_eq_sumEq (u v : K[X][X]) : sumEqGtMonomialDerivative (u + v) = sumEqGtMonomialDerivative u + sumEqGtMonomialDerivative v := by
  ext1 i; simp [sumEq_coeff_eq_derivative_coeff]

private theorem sumEq_eq_derivative (c : K[X]) : sumEqGtMonomialDerivative (C c) = C (derivative c) := by
  ext1 i; rw [sumEq_coeff_eq_derivative_coeff, coeff_C, coeff_C]; split_ifs <;> simp

private theorem sumEq_mul_eq_sumEq (u : K[X][X]) : sumEqGtMonomialDerivative (u * X) = sumEqGtMonomialDerivative u * X := by
  ext1 i; rcases i with _ | i <;> simp [sumEq_coeff_eq_derivative_coeff]

private theorem sumEq_mul_eq_sumEq2 (u : K[X][X]) (c : K[X]) :
    sumEqGtMonomialDerivative (u * C c) = sumEqGtMonomialDerivative u * C c + u * C (derivative c) := by
  ext1 i; simp [sumEq_coeff_eq_derivative_coeff, coeff_mul_C, derivative_mul]

private theorem derivative_aevalOne_eq_aevalOne_pderiv_one (F : Arithmetic2.D.mvPolynomialFinSection K) :
    derivative (aevalOneDefEqMap F) = aevalOneDefEqMap (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [aevalOneDefEqMap]
  | add P Q hP hQ => simp only [aevalOneDefEqMap, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [aevalOneDefEqMap, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring

private theorem derivative_aevalOne_eq_aevalOne (P : MvPolynomial (Fin 3) K) :
    derivative (aevalOneDef P) = aevalOneDef (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [aevalOneDef]
  | add P Q hP hQ => simp only [aevalOneDef, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [aevalOneDef, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring
    · simp [MvPolynomial.pderiv_X]; ring

private theorem sumEq_aevalOne_eq_aevalOne (P : MvPolynomial (Fin 3) K) :
    sumEqGtMonomialDerivative (aevalOneDef P) = aevalOneDef (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [aevalOneDef, Polynomial.algebraMap_apply, sumEq_eq_derivative]
  | add P Q hP hQ => simp only [aevalOneDef, map_add, sumEq_add_eq_sumEq] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [aevalOneDef, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X] using hP
    · simp [MvPolynomial.pderiv_X, sumEq_mul_eq_sumEq, hP]; ring
    · simp [MvPolynomial.pderiv_X, sumEq_mul_eq_sumEq2, hP]; ring

theorem varWt_coeff_eq_pderiv_coeff (i : Fin 2) (G : (Arithmetic2.D.mvPolynomialFinSection K)[X]) (n : ℕ) : (Arithmetic2.D.varWt i G).coeff n
    = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [Arithmetic2.D.varWt, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private theorem derivative_aevalOne_eq_aevalOne_derivative (G : (Arithmetic2.D.mvPolynomialFinSection K)[X]) :
    derivative (aevalOne G) = aevalOne (derivative G) := by
  simp only [aevalOne, derivative_map]

private theorem aevalOne_varWt_one_eq (G : (Arithmetic2.D.mvPolynomialFinSection K)[X]) :
    aevalOne (Arithmetic2.D.varWt 1 G) = sumEqGtMonomialDerivative (aevalOne G) := by
  ext1 n
  rw [aevalOne_coeff_eq, sumEq_coeff_eq_derivative_coeff, aevalOne_coeff_eq, varWt_coeff_eq_pderiv_coeff,
    derivative_aevalOne_eq_aevalOne_pderiv_one]

private theorem mul_derivative_coeff_eq_mul_coeff {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private theorem zero_mul_varWt_zero {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]} (hG : Arithmetic2.D.Covec a N G) :
    C (MvPolynomial.X 0) * Arithmetic2.D.varWt 0 G + C (MvPolynomial.X 1) * Arithmetic2.D.varWt 1 G +
      C (a : Arithmetic2.D.mvPolynomialFinSection K) * (X * derivative G) = C ((a * N : ℕ) : Arithmetic2.D.mvPolynomialFinSection K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, varWt_coeff_eq_pderiv_coeff, mul_derivative_coeff_eq_mul_coeff]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h : ((a * (N - n) : ℕ) : Arithmetic2.D.mvPolynomialFinSection K) + (a : Arithmetic2.D.mvPolynomialFinSection K) * n = ((a * N : ℕ) :
        Arithmetic2.D.mvPolynomialFinSection K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← mul_add, Nat.sub_add_cancel hn]
    linear_combination e + G.coeff n * h
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

private theorem aevalOne_varWt_zero_add {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]}
    (hG : Arithmetic2.D.Covec a N G) :
    aevalOne (Arithmetic2.D.varWt 0 G) + C X * sumEqGtMonomialDerivative (aevalOne G) +
      C (a : K[X]) * (X * derivative (aevalOne G)) =
      C ((a * N : ℕ) : K[X]) * aevalOne G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom)
    (zero_mul_varWt_zero hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    ← derivative_map] at e
  rw [← aevalOne_varWt_one_eq]
  simpa [aevalOne] using e

private theorem map_eq_map4 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (fn53 G) = fn53 (G.map (MvPolynomial.map f)) := by
  simp only [fn53, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

private theorem aevalOne_eq_aevalOne (G : (Arithmetic2.D.mvPolynomialFinSection K)[X]) :
    aevalOneDef (fn53 G) = aevalOne G := by
  change (MvPolynomial.aeval _).toRingHom (eval₂ _ _ G) = _
  rw [aevalOne, Polynomial.map, Polynomial.hom_eval₂]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

private theorem add_mul_le {a : ℕ} {n : ℤ} {u : K[X][X]} :
    CoeffNeZero a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  refine ⟨fun h i j hij => ?_, fun h i hi => h i _ (leadingCoeff_ne_zero.mpr hi)⟩
  have h1 := h i fun e => hij (by rw [e, coeff_zero])
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
  linarith

private theorem coeffNe_add_natDegree_mul2 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : CoeffNeZero a n u) (c : K[X]) :
    CoeffNeZero a (n + c.natDegree) (C c * u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using CoeffNeZero.trivObj (K := K) (a := a) _
  · exact (CoeffNeZero.coeffNe_add_natDegree_mul hc).mpr hu

private theorem coeffNe_sum_mem {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, CoeffNeZero a n (f i)) : CoeffNeZero a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (CoeffNeZero a n) (fun _ _ => CoeffNeZero.add) (CoeffNeZero.trivObj n) hf

private theorem coeffNe_mul_pow {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : CoeffNeZero a n u) (k : ℕ) :
    CoeffNeZero a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using CoeffNeZero.coeffNe_add_mul_pow (K := K) (a := a) 0 0
  | succ k ih => rw [pow_succ]; convert ih.mul hu using 1; push_cast; ring

private theorem coeffNe_mul_aevalOne {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]}
    (hG : Arithmetic2.D.Covec a N G) : CoeffNeZero a (a * N) (aevalOne G) := by
  intro i hi
  rw [aevalOne_coeff_eq] at hi ⊢
  by_cases upperEndToNNRealDefToNNGe : i ≤ N
  · have h1 := aevalOne_natDegree_le2 (hG.hom i upperEndToNNRealDefToNNGe)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel upperEndToNNRealDefToNNGe]
    have h3 : ((aevalOneDefEqMap (G.coeff i)).natDegree + a * i : ℕ) ≤ a * N := by omega
    exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi
    exact (hi (by simp [aevalOneDefEqMap])).elim

private theorem aevalOne_eq_sum_mem (P : MvPolynomial (Fin 3) K) :
    aevalOneDef P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [aevalOneDef, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

private theorem coeffNe_aevalOne {a e : ℕ} {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (oneDefEqZero a) e) : CoeffNeZero a e (aevalOneDef P) := by
  rw [add_mul_le]
  intro i j hij
  rw [aevalOne_eq_sum_mem, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  split_ifs at hm0 with h1 h2
  · rw [coeff_C_mul_X_pow] at hm0
    split_ifs at hm0 with h3
    · have : m 2 + a * m 1 ≤ e := by
        rw [← hP (MvPolynomial.mem_support_iff.mp hm)]
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, oneDefEqZero]
        nlinarith
      obtain rfl : i = m 1 := by omega
      subst h3
      exact_mod_cast this
    · exact (hm0 rfl).elim
  · exact (hm0 (coeff_zero j)).elim
  · exact (hm0 (coeff_zero j)).elim

private def sumMemRange (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis
      (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) * derivative G ^ k

private theorem dvd_norm_derivative_sub (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) -
      sumMemRange G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have h9 : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have h6 : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [χ]
  rw [aeval_eq_sum_range, h6, Finset.sum_range_succ', pow_zero,
    ← Algebra.algebraMap_eq_smul_one] at h9
  have hb : AdjoinRoot.mk G (sumMemRange G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [sumMemRange, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow,
    map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * h9

private theorem coeffNe_mul_sub_one {a N : ℕ} {G : K[X][X]} (hG : G.Monic)
    (h6 : G.natDegree = N) (hN : 1 ≤ N) (hw : CoeffNeZero a (a * N) G) :
    CoeffNeZero a (a * (N - 1) * (N - 1)) (sumMemRange G hG) := by
  have hw' : CoeffNeZero a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : CoeffNeZero a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    convert hw.coeffNe_sub_derivative using 1; push_cast [Nat.cast_sub hN]; ring
  refine coeffNe_sum_mem _ _ fun k hk => ?_
  rw [Finset.mem_range, h6] at hk
  refine CoeffNeZero.mono ?_ (coeffNe_add_natDegree_mul2 (coeffNe_mul_pow hd k) _)
  have h1 := leftMulMatrix_powerBasis'_basis_coeff hG h6 hw' hd (i := N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 := (Nat.cast_le (α := ℤ)).mpr (e1 ▸ Nat.add_le_add_left h2 (k * (a * (N - 1))))
  push_cast [Nat.cast_sub hN] at h3 ⊢
  linarith

private theorem mvPolynomial_add_one_isHomogeneous (n : ℕ) :
    ((n : Arithmetic2.D.mvPolynomialFinSection K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem derivative_coeff_isHomogeneous_mul {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]}
    (hG : Arithmetic2.D.Covec a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · convert (hG.hom (i + 1) hi).mul (mvPolynomial_add_one_isHomogeneous (K := K) i)
      using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_eq_zero {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]} (hG : Arithmetic2.D.Covec a N G)
    {i : ℕ} (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem mulVar_coeff_eq_mul (G : (Arithmetic2.D.mvPolynomialFinSection K)[X]) (α β : K) (lam : Arithmetic2.D.mvPolynomialFinSection K) (i : ℕ) :
    (Arithmetic2.D.mulVarWtZero G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) *
        ((i : Arithmetic2.D.mvPolynomialFinSection K) + 1)) := by
  simp [Arithmetic2.D.mulVarWtZero, varWt_coeff_eq_pderiv_coeff, coeff_derivative]

private theorem mulVar_coeff_eq_zero {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]}
    (hG : Arithmetic2.D.Covec a N G) (α β : K) (lam : Arithmetic2.D.mvPolynomialFinSection K) {i : ℕ} (hi : N ≤ i) :
    (Arithmetic2.D.mulVarWtZero G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | rfl
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [mulVar_coeff_eq_mul, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1)
    (by rw [hG.deg]; omega), hc]
  simp

private theorem mulVar_coeff_isHomogeneous_mul {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]}
    (hG : Arithmetic2.D.Covec a N G) (ha : 1 ≤ a) (α β : K) {lam : Arithmetic2.D.mvPolynomialFinSection K}
    (isHomogeneousSubOne2 : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((Arithmetic2.D.mulVarWtZero G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have h8 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 h8
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul
      ((hG.hom i hi.le).pderiv (i := 0))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul
      ((hG.hom i hi.le).pderiv (i := 1))
    have h9 := isHomogeneousSubOne2.mul ((hG.hom (i + 1) hi).mul
      (mvPolynomial_add_one_isHomogeneous (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at h9
    rw [mulVar_coeff_eq_mul]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at h9
    exact (t1.add t2).add h9
  · rw [mulVar_coeff_eq_zero hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem mulVar_coeff_eq_zero2 {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]}
    (hG : Arithmetic2.D.Covec a N G) (ha : 1 ≤ a) (α β : K) (lam : Arithmetic2.D.mvPolynomialFinSection K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (Arithmetic2.D.mulVarWtZero G α β lam).coeff i = 0 := by
  refine mulVar_coeff_eq_zero hG α β lam (not_lt.mp fun h => ?_)
  have h8 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at h8
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

private theorem aevalOne_mulVar_eq_mul (G : (Arithmetic2.D.mvPolynomialFinSection K)[X]) (α β : K)
    (lam : Arithmetic2.D.mvPolynomialFinSection K) :
    aevalOne (Arithmetic2.D.mulVarWtZero G α β lam) = C (C α) * aevalOne (Arithmetic2.D.varWt 0 G) +
      C (C β) * sumEqGtMonomialDerivative (aevalOne G) +
        C (aevalOneDefEqMap lam) * derivative (aevalOne G) := by
  rw [← aevalOne_varWt_one_eq, derivative_aevalOne_eq_aevalOne_derivative]
  simp [Arithmetic2.D.mulVarWtZero, aevalOne, aevalOneDefEqMap, Polynomial.map_add, Polynomial.map_mul]

theorem oneLe_aevalOne_map_field {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p]
    {a N : ℕ} {fn299 : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K}
    (hL : MonicNatExistsLam p K a N fn299 C0) :
    ∃ b : K[X][X], One_leOneLe p a N (aevalOne (fn299.map (MvPolynomial.map field10))) b
      (aevalOneDef C0)
      (aevalOneDefEqMap (Arithmetic2.D.eq52 (fn299.map (MvPolynomial.map field10))
        (derivative (fn299.map (MvPolynomial.map field10))))) := by
  obtain ⟨α, β, lam, hd⟩ := hL.existsLamMvPolynomial
  set G := fn299.map (MvPolynomial.map field10) with x2
  have hF := hd.covec
  have hm := aevalOne_monic hF
  have h6 := aevalOne_natDegree_eq2 hF
  have ha := hd.one_le
  have hN2 := hd.two_le
  have hD := isHomogeneous_mul hF (derivative_coeff_isHomogeneous_mul hF)
    fun i hi => derivative_coeff_eq_zero hF hi
  have hΦ := isHomogeneous_mul hF
    (mulVar_coeff_isHomogeneous_mul hF ha α β hd.isHomogeneousSubOne)
    fun i hi => mulVar_coeff_eq_zero2 hF ha α β lam hi
  have hnorm : aevalOneDefEqMap (Arithmetic2.D.eq52 G (derivative G)) =
      Algebra.norm K[X] (AdjoinRoot.mk (aevalOne G) (derivative (aevalOne G))) := by
    rw [derivative_aevalOne_eq_aevalOne_derivative]
    exact norm_eq_norm_map (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have h9 : (aevalOneDefEqMap (Arithmetic2.D.eq52 G (derivative G))).natDegree =
      a * N * (N - 1) := by
    rw [aevalOne_natDegree_eq hD hL.evalZeroOne]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨sumMemRange _ hm, ha, hN2, hm, h6, coeffNe_mul_aevalOne hF,
    irreducible_aevalOne hF hd.irreducible, hnorm, h9,
    coeffNe_mul_sub_one hm h6 (by omega) (coeffNe_mul_aevalOne hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact dvd_norm_derivative_sub _ hm
  · convert coeffNe_aevalOne hL.isWeightedHomogeneous using 1; push_cast; ring
  · have h1 : aevalOneDef (MvPolynomial.pderiv 1 (fn53 G)) =
        derivative (aevalOne G) := by
      rw [← derivative_aevalOne_eq_aevalOne, aevalOne_eq_aevalOne]
    have h2 := aevalOne_eq_aevalOne G
    have h3 : aevalOneDef (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by
      simp [aevalOneDef]
    rw [derivative_aevalOne_eq_aevalOne, hL.pderivEq 1, map_eq_map4, ← x2]
    simp only [aevalOneDef] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : aevalOneDef (MvPolynomial.pderiv 2 (fn53 G)) =
        sumEqGtMonomialDerivative (aevalOne G) := by
      rw [← sumEq_aevalOne_eq_aevalOne, aevalOne_eq_aevalOne]
    have h2 := aevalOne_eq_aevalOne G
    have h3 : aevalOneDef (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by
      simp [aevalOneDef]
    rw [sumEq_aevalOne_eq_aevalOne, hL.pderivEq 2, map_eq_map4, ← x2]
    simp only [aevalOneDef] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, powSubOneStructureOneLe]
  · refine ⟨C (aevalOneDefEqMap lam) - C (C ((a : K) * α)) * X, C (C β - C α * X),
      fun h hΔ m2 => ?_⟩
    have key : AdjoinRoot.mk (aevalOne G)
        ((C (aevalOneDefEqMap lam) - C (C ((a : K) * α)) * X) * derivative (aevalOne G) +
          C (C β - C α * X) * sumEqGtMonomialDerivative (aevalOne G)) =
        AdjoinRoot.mk (aevalOne G) (aevalOne (Arithmetic2.D.mulVarWtZero G α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := aevalOne_varWt_zero_add hF
      rw [aevalOne_mulVar_eq_mul]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : aevalOneDefEqMap (Arithmetic2.D.eq52 G (Arithmetic2.D.mulVarWtZero G α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (aevalOne G)
          (aevalOne (Arithmetic2.D.mulVarWtZero G α β lam))) :=
      norm_eq_norm_map (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at m2
    have h0 : h ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff.mp hΔ, natDegree_zero] at h9
      omega
    have := hd.dvdImp (sumMemRange5 h.natDegree h) (sumMem_natDegree_dvd2 hD hΔ)
      (sumMem_natDegree_dvd2 hΦ m2)
    rwa [sumMem_natDegree_totalDegree_eq h0] at this

end ExplicitBounds2.Curves
