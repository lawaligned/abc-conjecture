import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.AbsWeightOneEq

noncomputable section

namespace ExplicitBounds2.FactPrimeFieldCharPZero

open MvPolynomial NSAux32

variable (p : ℕ)

section Twist

variable {R : Type} [CommRing R] {s m : ℕ}

private theorem prod_eq_gt_one (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) =
      ∏ i, ξ i ^ Finsupp.weight (NSEq.oneEqPowOne p i) b := by
  classical
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [NSEq.oneEqPowOne, Ne.symm hi]) (by simp)]
  simp [NSEq.oneEqPowOne, ← pow_mul, mul_comm]

private theorem aeval_fin_eq_gt2 (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (NSEq.oneEqPowOne p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc, ← prod_eq_gt_one]
  simp only [mul_pow, Finsupp.prod, map_prod, map_pow, Finset.prod_mul_distrib]

private theorem aeval_fin_eq_gt_one_pow_add (ξ : Fin s → R) (Q : NSEq.mvPolynomialFinDef R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (NSEq.oneEqPowOne p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  simp only [map_sum, coeff_sum, aeval_fin_eq_gt2, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, zero_mul]

private theorem eval₂_eq_gt_mul_field_one_pow {A : Type} [CommRing A] (ξ field47 : Fin s → R)
    (hξ : ∀ i, ξ i * field47 i = 1) (f : R →+* A) (x : Fin s × Fin m → A)
    (Q : NSEq.mvPolynomialFinDef R s m) :
    eval₂ f (fun v => x v * f (field47 v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) =
      eval₂ f x Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, aeval_X, eval₂_mul, hP, eval₂_mul, eval₂_C, eval₂_X, mul_left_comm (f _), map_pow,
      ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one, eval₂_mul, eval₂_X]

private theorem field_pow_mul_pow {K : Type} [Field K] [Algebra K R] {H : ℕ}
    (Φ : NSEq.SpaceImpSubmodule K R s H) {ξ field47 : R} (hξ : ξ * field47 = 1) (h₁ : ξ ∈ Φ.space 1) (h₂ :
        field47 ∈ Φ.space 1)
    {N d e : ℕ} (hle : d ≤ N + e) (h6 : N ≤ d + e) : field47 ^ N * ξ ^ d ∈ Φ.space e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm field47, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (pow_mem_space_mul Φ h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_right_comm, ← mul_pow, mul_comm field47, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (pow_mem_space_mul Φ h₂ k)

end Twist

variable [Fact p.Prime]

def prodPowMulAevalFin {R : Type} [CommRing R] {s m : ℕ} (ξ field47 : Fin s → R) (N : ℕ)
    (Q : NSEq.mvPolynomialFinDef R s m) : NSEq.mvPolynomialFinDef R s m :=
  C ((∏ i, field47 i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

omit [Fact p.Prime] in
private theorem prodPow_field_coeff_eq {R : Type} [CommRing R] {s m : ℕ} (ξ field47 : Fin s → R) (N : ℕ)
    (Q : NSEq.mvPolynomialFinDef R s m) (b : Fin s × Fin m →₀ ℕ) :
    (prodPowMulAevalFin p ξ field47 N Q).coeff b =
      (∏ i, field47 i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (NSEq.oneEqPowOne p i) b) := by
  rw [prodPowMulAevalFin, coeff_C_mul, aeval_fin_eq_gt_one_pow_add]

variable {p} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem pred_addOne_prodPow_field {s H m l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : NSEq.SpaceImpSubmodule K R s H) (ξ field47 : Fin s → R) (Q : NSEq.mvPolynomialFinDef R s m)
    (hξ : ∀ i, ξ i * field47 i = 1 ∧ ξ i ∈ Φ.space 1 ∧ field47 i ∈ Φ.space 1)
    (h6 : ∀ b ∈ Q.support, AbsWeightOneEq p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    Pred19 (NSEq.addOneMul p) w₀ (prodPowMulAevalFin p ξ field47 (l * p ^ m) Q) ∧
      (∀ b, (prodPowMulAevalFin p ξ field47 (l * p ^ m) Q).coeff b ∈ Φ.space (D + s * c * p ^ m)) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
        f (∏ i, ξ i) ^ (l * p ^ m) *
          eval₂ f (fun v => x v * f (field47 v.1) ^ p ^ ((v.2 : ℕ) + 1))
            (prodPowMulAevalFin p ξ field47 (l * p ^ m) Q) := by
  refine ⟨fun b hb => ?_, fun b => ?_, fun A _ f x => ?_⟩
  · rw [mem_support_iff, prodPow_field_coeff_eq] at hb
    exact (h6 b (mem_support_iff.mpr fun h => hb (by rw [h, zero_mul, mul_zero]))).2.1
  · rw [prodPow_field_coeff_eq]
    by_cases hb : b ∈ Q.support
    · rw [← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
      refine Φ.mono (le_of_eq (by simp [mul_assoc])) (Φ.mul_mem (hD b)
        (prod_mem_space_sum Φ Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      have hi := abs_le.mp ((h6 b hb).1 i)
      exact field_pow_mul_pow Φ (hξ i).1 (hξ i).2.1 (hξ i).2.2 (by zify; linarith)
        (by zify; linarith)
    · rw [notMem_support_iff.mp hb, zero_mul, mul_zero]
      exact (Φ.space _).zero_mem
  · rw [prodPowMulAevalFin, eval₂_mul, eval₂_C, eval₂_eq_gt_mul_field_one_pow p ξ field47 (fun i => (hξ i).1), ← mul_assoc,
      map_pow, ← mul_pow, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => (hξ i).1, map_one, one_pow, one_mul]

end ExplicitBounds2.FactPrimeFieldCharPZero
