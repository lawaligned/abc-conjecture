import Arithmetic.ExplicitBounds.SumMemMvPolynomialEqNatAbs
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace ExplicitBounds2.NSAlgOfSize.NS206
open MvPolynomial

namespace NSLeTotalDegree

variable {σ : Type}

theorem sumMem_eq_sum_mem_coeff_natAbs2 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    ExplicitBounds2.sumMemSupportCoeffNatAbs P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold ExplicitBounds2.sumMemSupportCoeffNatAbs
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem sumMem_zero_mvPolynomial_eq_zero : ExplicitBounds2.sumMemSupportCoeffNatAbs (0 : MvPolynomial σ ℤ) = 0 := by
  simp [ExplicitBounds2.sumMemSupportCoeffNatAbs]

theorem sumMem_add_le_sumMem_add_sumMem2 (P Q : MvPolynomial σ ℤ) : ExplicitBounds2.sumMemSupportCoeffNatAbs (P + Q) ≤ ExplicitBounds2.sumMemSupportCoeffNatAbs P + ExplicitBounds2.sumMemSupportCoeffNatAbs Q :=
    by
  classical
  rw [sumMem_eq_sum_mem_coeff_natAbs2 (P + Q) (P.support ∪ Q.support) support_add,
    sumMem_eq_sum_mem_coeff_natAbs2 P (P.support ∪ Q.support) Finset.subset_union_left,
    sumMem_eq_sum_mem_coeff_natAbs2 Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sumMem_sum_mem_le_sum_mem_sumMem2 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ExplicitBounds2.sumMemSupportCoeffNatAbs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ExplicitBounds2.sumMemSupportCoeffNatAbs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sumMem_zero_mvPolynomial_eq_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sumMem_add_le_sumMem_add_sumMem2 _ _).trans (Nat.add_le_add_left ih _)

theorem sumMem_monomial_eq_natAbs (m : σ →₀ ℕ) (c : ℤ) : ExplicitBounds2.sumMemSupportCoeffNatAbs (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, sumMem_zero_mvPolynomial_eq_zero]
  · simp [ExplicitBounds2.sumMemSupportCoeffNatAbs, support_monomial, hc]

theorem sumMem_mul_le_sumMem_mul_sumMem3 (P Q : MvPolynomial σ ℤ) : ExplicitBounds2.sumMemSupportCoeffNatAbs (P * Q) ≤ ExplicitBounds2.sumMemSupportCoeffNatAbs P * ExplicitBounds2.sumMemSupportCoeffNatAbs Q :=
    by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans ?_
  unfold ExplicitBounds2.sumMemSupportCoeffNatAbs
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, sumMem_monomial_eq_natAbs, Int.natAbs_mul]

theorem sumMem_one_mvPolynomial_eq_one : ExplicitBounds2.sumMemSupportCoeffNatAbs (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', sumMem_monomial_eq_natAbs]
  rfl

theorem sumMem_prod_mem_le_prod_mem_sumMem2 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ExplicitBounds2.sumMemSupportCoeffNatAbs (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ExplicitBounds2.sumMemSupportCoeffNatAbs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sumMem_one_mvPolynomial_eq_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (sumMem_mul_le_sumMem_mul_sumMem3 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem sumMem_pow_le_sumMem_pow2 (P : MvPolynomial σ ℤ) (n : ℕ) : ExplicitBounds2.sumMemSupportCoeffNatAbs (P ^ n) ≤ ExplicitBounds2.sumMemSupportCoeffNatAbs P ^ n := by
  simpa using sumMem_prod_mem_le_prod_mem_sumMem2 (Finset.range n) fun _ => P

theorem le_totalDegree2 (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem pderiv_totalDegree_le_totalDegree (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤
    P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem sumMem_pderiv_le_totalDegree_mul_sumMem (P : MvPolynomial σ ℤ) (i : σ) :
    ExplicitBounds2.sumMemSupportCoeffNatAbs (pderiv i P) ≤ P.totalDegree * ExplicitBounds2.sumMemSupportCoeffNatAbs P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, sumMem_monomial_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (le_totalDegree2 P ha i)

variable {τ : Type}

end NSLeTotalDegree

end ExplicitBounds2.NSAlgOfSize.NS206
