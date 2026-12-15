import Arithmetic.ExplicitBounds.Zero.ElimEqGt

section

namespace ExplicitBounds2.NS393.Zero4
open MvPolynomial NSAux32 CoreLib.JetTheory.Jet
open scoped Pointwise

theorem factPrime12 : FactPrimeFieldDecidableEqEquiv := by
  classical
  intro p _ K _ ι _ n e m D q hc ht a ha l
  let w : (VarT fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 = l then p ^ v.1.2 else 0
  change Finsupp.weight w a ≤ (D + 1) * p ^ m
  unfold sumMemSupportRenameEq at ha
  obtain ⟨b, hb, ha⟩ := Finset.mem_biUnion.mp (support_sum ha)
  obtain ⟨x2, h12, a3, h3, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
  obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h12)
  have hM1 := IsWeightedHomogeneous.prod (R := K) (w := w) Finset.univ
    (fun i => X (zeroDefZero m (e.symm i)) ^ (D * p ^ m - Finsupp.weight
        (NSEq.oneEqPowOne p i) b))
    (fun i => (D * p ^ m - Finsupp.weight (NSEq.oneEqPowOne p i) b) • w
        (zeroDefZero m (e.symm i)))
    (fun i _ => (isWeightedHomogeneous_X K w _).pow _)
  have hM2 := IsWeightedHomogeneous.prod (R := K) (w := w) b.support
    (fun v => X (oneAddOneDefSumMem m (e.symm v.1, v.2)) ^ b v)
    (fun v => b v • w (oneAddOneDefSumMem m (e.symm v.1, v.2)))
    (fun v _ => (isWeightedHomogeneous_X K w _).pow _)
  have h6 := hM1 (mem_support_iff.mp h2)
  have x3 := hM2 (mem_support_iff.mp h3)
  have h8 : (∑ i, (D * p ^ m - Finsupp.weight (NSEq.oneEqPowOne p i) b) • w (zeroDefZero m
      (e.symm i))) =
      D * p ^ m - Finsupp.weight (NSEq.oneEqPowOne p (e l)) b := by
    have : ∀ i, (D * p ^ m - Finsupp.weight (NSEq.oneEqPowOne p i) b) • w (zeroDefZero m
        (e.symm i)) =
        if i = e l then D * p ^ m - Finsupp.weight (NSEq.oneEqPowOne p i) b else 0 := by
      intro i
      simp only [w, zeroDefZero, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
      split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h9 : (∑ v ∈ b.support, b v • w (oneAddOneDefSumMem m (e.symm v.1, v.2))) =
      Finsupp.weight (NSEq.oneEqPowOne p (e l)) b := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [w, oneAddOneDefSumMem, NSEq.oneEqPowOne, Equiv.symm_apply_eq]
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp
    ((support_rename_of_injective (p := q.coeff b) (f := fun i => zeroDefZero m (e.symm i)) (by
      intro i j hij
      simpa [zeroDefZero] using congrArg (fun v : VarT fun _ : ι => m + 1 => v.1.1) hij)) ▸ h1)
  have hw1 :
      Finsupp.weight w (Finsupp.mapDomain (fun i => zeroDefZero m (e.symm i)) a0) ≤ p ^ m := by
    rw [Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index (by simp) (by intros; exact add_mul _ _ _)]
    have hle : a0 ∈ {a : Fin n →₀ ℕ | ∀ i, a i ≤ p ^ m} := by
      have h := hc b
      unfold restrictSupportAbsLe restrictSupport at h
      exact (show ((q.coeff b).support : Set (Fin n →₀ ℕ)) ⊆ _ from h) ha0
    replace hle := hle (e l)
    calc a0.sum (fun i c => c • w (zeroDefZero m (e.symm i)))
        = a0.sum (fun i c => if i = e l then c else 0) := by
          refine Finsupp.sum_congr fun i _ => ?_
          simp only [w, zeroDefZero, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
          split_ifs <;> simp
      _ ≤ a0 (e l) := by
          rw [Finsupp.sum, Finset.sum_ite_eq']
          split_ifs <;> simp
      _ ≤ p ^ m := hle
  have hbl := ht b hb (e l)
  rw [map_add, map_add, h6, x3, h8, h9]
  rw [add_mul, one_mul]
  omega

end ExplicitBounds2.NS393.Zero4
