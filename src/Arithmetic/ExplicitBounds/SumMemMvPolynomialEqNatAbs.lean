import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

section

namespace ExplicitBounds2
open MvPolynomial

variable {σ : Type}

def sumMemSupportCoeffNatAbs (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem monomial_totalDegree_le_sum (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e :=
  totalDegree_monomial_le m c

private theorem sumMem_eq_sum_mem_coeff_natAbs2 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : sumMemSupportCoeffNatAbs P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem sumMem_add_le_sumMem_add_sumMem2 (P Q : MvPolynomial σ ℤ) : sumMemSupportCoeffNatAbs (P + Q) ≤ sumMemSupportCoeffNatAbs P + sumMemSupportCoeffNatAbs Q := by
  classical
  rw [sumMem_eq_sum_mem_coeff_natAbs2 support_add, sumMem_eq_sum_mem_coeff_natAbs2 Finset.subset_union_left,
    sumMem_eq_sum_mem_coeff_natAbs2 Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem sumMem_sub_eq_sumMem4 (P : MvPolynomial σ ℤ) : sumMemSupportCoeffNatAbs (-P) = sumMemSupportCoeffNatAbs P := by
  simp [sumMemSupportCoeffNatAbs]

theorem sumMem_monomial_eq_natAbs (m : σ →₀ ℕ) (c : ℤ) : sumMemSupportCoeffNatAbs (monomial m c) = c.natAbs := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [sumMemSupportCoeffNatAbs]
  · simp [sumMemSupportCoeffNatAbs, support_monomial, hc]

theorem sumMem_zero_mvPolynomial_eq_zero : sumMemSupportCoeffNatAbs (0 : MvPolynomial σ ℤ) = 0 := by
  simp [sumMemSupportCoeffNatAbs]

theorem sumMem_one_mvPolynomial_eq_one : sumMemSupportCoeffNatAbs (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, sumMem_monomial_eq_natAbs, Int.natAbs_one]

theorem sumMem_sum_mem_le_sum_mem_sumMem2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs (∑ j ∈ s, f j) ≤ ∑ j ∈ s, sumMemSupportCoeffNatAbs (f j) :=
  Finset.le_sum_of_subadditive sumMemSupportCoeffNatAbs sumMem_zero_mvPolynomial_eq_zero.le sumMem_add_le_sumMem_add_sumMem2 s f

theorem sumMem_mul_le_sumMem_mul_sumMem3 (P Q : MvPolynomial σ ℤ) : sumMemSupportCoeffNatAbs (P * Q) ≤ sumMemSupportCoeffNatAbs P * sumMemSupportCoeffNatAbs Q := by
  calc sumMemSupportCoeffNatAbs (P * Q)
      = sumMemSupportCoeffNatAbs (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans <| Finset.sum_le_sum fun a _ =>
          (sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans_eq <| by simp_rw [sumMem_monomial_eq_natAbs]
    _ = sumMemSupportCoeffNatAbs P * sumMemSupportCoeffNatAbs Q := by
        simp_rw [sumMemSupportCoeffNatAbs, Finset.sum_mul_sum, Int.natAbs_mul]

theorem sumMem_pow_le_sumMem_pow2 (P : MvPolynomial σ ℤ) (k : ℕ) : sumMemSupportCoeffNatAbs (P ^ k) ≤ sumMemSupportCoeffNatAbs P ^ k := by
  induction k with
  | zero => simp [sumMem_one_mvPolynomial_eq_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (sumMem_mul_le_sumMem_mul_sumMem3 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem sumMem_prod_mem_le_prod_mem_sumMem2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sumMemSupportCoeffNatAbs (∏ j ∈ s, f j) ≤ ∏ j ∈ s, sumMemSupportCoeffNatAbs (f j) :=
  Finset.le_prod_of_submultiplicative sumMemSupportCoeffNatAbs sumMem_one_mvPolynomial_eq_one.le sumMem_mul_le_sumMem_mul_sumMem3 s f

theorem le_pow18 {X : ℕ} (hX : 2 ≤ X) (b : ℕ) : b ≤ X ^ b :=
  (Nat.lt_pow_self hX).le

theorem sumMem_mvPolynomial_eq_natAbs (c : ℤ) : sumMemSupportCoeffNatAbs (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, sumMem_monomial_eq_natAbs]

theorem sumMem_mvPolynomial_eq_one (i : σ) : sumMemSupportCoeffNatAbs (X i : MvPolynomial σ ℤ) = 1 :=
  sumMem_monomial_eq_natAbs _ 1

end ExplicitBounds2
