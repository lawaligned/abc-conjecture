import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMemRangeTeichmullerCoeff
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
theorem mul_sum_mem_range {R : Type*} [CommRing R] (y t : R) (n : ℕ) :
    y * ∑ i ∈ Finset.range n, t ^ (n - 1 - i) * (-(y - t)) ^ i = t ^ n - (-(y - t)) ^ n := by
  have h := geom_sum₂_mul (-(y - t)) t n
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (t ^ (n - 1 - i)) ((-(y - t)) ^ i))]
  linear_combination (-1 : R) * h

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

theorem sub_teichmuller_coeff_zero_coeff_zero_eq (y : WittVector p S) :
    (y - WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0 := by
  change WittVector.constantCoeff (y - WittVector.teichmuller p (y.coeff 0)) = 0
  rw [map_sub]
  change y.coeff 0 - (WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self]

theorem sub_coeff_zero_eq {x : WittVector p S} (hx : x.coeff 0 =
    0) : (-x).coeff 0 = 0 := by
  change WittVector.constantCoeff (-x) = 0
  rw [map_neg]
  change -(x.coeff 0) = 0
  rw [hx, neg_zero]

theorem eq_verschiebung {v : WittVector p S} (fn94 : v.coeff 0 = 0) :
    ∃ w : WittVector p S, v = WittVector.verschiebung w := by
  refine ⟨WittVector.mk p (fun i => v.coeff (i + 1)), ?_⟩
  ext i
  cases i with
  | zero => rw [fn94, WittVector.verschiebung_coeff_zero]
  | succ i => rw [WittVector.verschiebung_coeff_succ]; rfl

theorem pow_eq_verschiebung_pow [CharP S p] {v : WittVector p S} (fn94 : v.coeff 0 = 0)
    (k : ℕ) : ∃ z : WittVector p S, v ^ k = WittVector.verschiebung^[k] z := by
  obtain ⟨w, rfl⟩ := eq_verschiebung fn94
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨WittVector.frobenius^[1] z * WittVector.frobenius^[k] w, ?_⟩
    rw [pow_succ, hz, ← WittVector.iterate_verschiebung_mul z w k 1]
    rfl

theorem pow_coeff_eq_zero3 [CharP S p] {v : WittVector p S} (fn94 : v.coeff 0 = 0)
    {k j : ℕ} (hj : j < k) : (v ^ k).coeff j = 0 := by
  obtain ⟨z, hz⟩ := pow_eq_verschiebung_pow fn94 k
  rw [hz]
  exact WittVector.iterate_verschiebung_coeff_eq_zero z hj

theorem sub_coeff_eq_coeff (a b : WittVector p S) (n : ℕ) (hb : ∀ i < n, b.coeff i = 0)
    {j : ℕ} (hj : j < n) : (a - b).coeff j = a.coeff j := by
  have hb' : WittVector.truncate n b = 0 := (RingHom.mem_ker).mp ((WittVector.mem_ker_truncate n
      b).mpr hb)
  have h1 : WittVector.truncate n (a - b) = WittVector.truncate n a := by
      rw [map_sub, hb', sub_zero]
  have h2 := congrArg (fun z : TruncatedWittVector p n S => z.coeff ⟨j, hj⟩) h1
  simpa only [WittVector.coeff_truncate] using h2

end Witt

theorem factPrime122 : FactPrimeCommRingCharPWittVector := by
  intro p _ S _ _ n y j hj
  have fn94 : (-(y - WittVector.teichmuller p (y.coeff 0))).coeff 0 = 0 :=
    sub_coeff_zero_eq (sub_teichmuller_coeff_zero_coeff_zero_eq y)
  rw [sumMemRangeTeichmullerCoeff, mul_sum_mem_range]
  exact sub_coeff_eq_coeff _ _ n (fun i hi => pow_coeff_eq_zero3 fn94 hi) hj

end ExplicitBounds2.SubspaceTheorem2
