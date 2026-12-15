import Arithmetic.ExplicitBounds.NSAddLePow.CoeffOneDiv

section

noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
open Polynomial

variable {R : Type} [CommRing R]

private def ltZeroDef {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0

private def prodMemRangeSubLtZero {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (ltZeroDef a i))

private theorem prodMem_add_one_eq {n : ℕ} (a : Fin n → R) (k : ℕ) :
    prodMemRangeSubLtZero a (k + 1) = prodMemRangeSubLtZero a k * (X - C (ltZeroDef a k)) :=
  Finset.prod_range_succ _ _

private theorem prodMem_monic {n : ℕ} (a : Fin n → R) (k : ℕ) : (prodMemRangeSubLtZero a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem prodMem_natDegree_eq [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (prodMemRangeSubLtZero a k).natDegree = k := by
  rw [prodMemRangeSubLtZero, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

private theorem prodMem_eq_prod_sub {n : ℕ} (a : Fin n → R) : prodMemRangeSubLtZero a n = ∏ i,
    (X - C (a i)) := by
  rw [prodMemRangeSubLtZero, ← Fin.prod_univ_eq_prod_range]
  simp [ltZeroDef]

private def eqGtCoeff {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (prodMemRangeSubLtZero a k).coeff i

private def eqGtEqAddOne {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0

private theorem isUnit_eqGt2 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    IsUnit (eqGtCoeff a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => prodMemRangeSubLtZero a k)
    fun k => (prodMem_natDegree_eq a k).le
  rw [Matrix.isUnit_iff_isUnit_det, eqGtCoeff, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (prodMemRangeSubLtZero a k).coeff k = 1 := fun k => by
    have := (prodMem_monic a k).coeff_natDegree
    rwa [prodMem_natDegree_eq] at this
  simp [hd]

private theorem sum_eqGt_mul_coeff {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, eqGtOneAddOne n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [eqGtOneAddOne, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have h6 : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [h6, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp

private theorem eqGt_prod_sub_mul [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    eqGtOneAddOne n (∏ i, (X - C (a i))) * eqGtCoeff a = eqGtCoeff a * eqGtEqAddOne a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [eqGtCoeff, Matrix.of_apply]
  rw [sum_eqGt_mul_coeff]
  have hsplit : ∀ j : Fin n, (prodMemRangeSubLtZero a j).coeff i * eqGtEqAddOne a j k =
      (if j = k then (prodMemRangeSubLtZero a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (prodMemRangeSubLtZero a j).coeff i else 0) := fun j => by
    simp only [eqGtEqAddOne, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : ltZeroDef a k = a k := by simp [ltZeroDef]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (prodMem_add_one_eq a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← prodMem_eq_prod_sub, mul_comm (prodMemRangeSubLtZero a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (prodMemRangeSubLtZero a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [prodMem_natDegree_eq]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (prodMemRangeSubLtZero a k).coeff    (n - 1) = 1 := by
      have := (prodMem_monic a k).coeff_natDegree
      rw [prodMem_natDegree_eq] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (prodMemRangeSubLtZero a) hn, hsucc]; ring

private theorem mul_eq_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp

private theorem aeval_isLowerTriangular_and_aeval {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (h : R[X]) : (aeval A h).IsLowerTriangular ∧ ∀ i, aeval A h i i = h.eval (A i i) := by
  induction h using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Matrix.algebraMap_eq_diagonal]
    exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨hp.1.add hq.1, fun i => by simp [hp.2, hq.2]⟩
  | monomial k c ih =>
    have he : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he]
    exact ⟨ih.1.mul hA, fun i => by
      rw [mul_eq_mul ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩

private theorem aeval_mul_eq_mul {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) =
        aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]

theorem commRing7 : CommRingIsDomainAlgebra := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := isUnit_eqGt2 a
  have hL : (eqGtEqAddOne a).IsLowerTriangular :=
      fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have h6 : j < k := hjk
    have h1 : j ≠ k := h6.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := h6; omega
    simp [eqGtEqAddOne, h1, h2]
  have hconj : aeval (eqGtOneAddOne n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (eqGtEqAddOne a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← aeval_mul_eq_mul (eqGt_prod_sub_mul a) h, ← hU, ← Matrix.coe_units_inv,
      mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (eqGtEqAddOne a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aeval_isLowerTriangular_and_aeval hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aeval_isLowerTriangular_and_aeval hL h).2]
  simp [eqGtEqAddOne]

end ExplicitBounds2.NS393.NSAddLePow
