import Arithmetic.ExplicitBounds.NSCommRingFin.FactPrime

section

noncomputable section

namespace ExplicitBounds2.NSCommRingFin

open Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

theorem LtCoeffMem.mono {c c' : ℝ} {a : WittVector p S} (h : LtCoeffMem p K n x c a) (hc : c ≤ c') :
    LtCoeffMem p K n x c' a :=
  fun j hj => monotone_wtLE p K n x (by gcongr) (h j hj)

variable (K n x) in
theorem ltCoeff_zero (c : ℝ) : LtCoeffMem p K n x c 0 := by
  intro j _
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem LtCoeffMem.ltCoeff_teichmuller_coeff_zero {c : ℝ} {a : WittVector p S} (h : LtCoeffMem p K n x c a) :
    LtCoeffMem p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
    exact zero_mem _

variable [CharP K p]

theorem ltCoeff_sum_mem2 {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, LtCoeffMem p K n x c (f i)) : LtCoeffMem p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (LtCoeffMem p K n x c) (fun _ _ => LtCoeffMem.add) (ltCoeff_zero K n x _) h

theorem LtCoeffMem.pow {c : ℕ} {a : WittVector p S} (ha : LtCoeffMem p K n x c a) (m : ℕ) :
    LtCoeffMem p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using ltCoeff_zero_wittVector K n x 1
  | succ m ih =>
    rw [pow_succ, add_one_mul]
    exact ih.mul ha

theorem LtCoeffMem.eval {c D : ℕ} (q : (WittVector p S)[X]) {θ : WittVector p S}
    (hq : ∀ m, LtCoeffMem p K n x c (q.coeff m)) (hθ : LtCoeffMem p K n x c θ)
    (hD : q.natDegree ≤ D) :
    LtCoeffMem p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine ltCoeff_sum_mem2 _ _ fun m hm => ((hq m).mul (hθ.pow m)).mono (Nat.cast_le.2 ?_)
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ (Finset.mem_range.1 hm)

end ExplicitBounds2.NSCommRingFin
