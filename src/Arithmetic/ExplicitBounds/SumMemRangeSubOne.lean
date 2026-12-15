import Arithmetic.CoreLib.JetTheory.TheoremVarTDep
import Support.NSAux.NSAddOnePow.VerschiebungEqPow

noncomputable section

namespace ExplicitBounds2

open CoreLib.JetTheory.Jet.NSEq13 (truncate_eq_truncate_iff_lt_coeff_eq)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

def sumMemRangeSubOne (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

theorem mul_sumMem_eq_teichmuller (n : ℕ) (D : WittVector p S) :
    D * sumMemRangeSubOne n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
    (WittVector.teichmuller p (D.coeff 0)) n
  have e : sumMemRangeSubOne n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
        WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) :=
    Finset.sum_congr rfl fun k _ => by rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]; ring
  rw [e]
  linear_combination (-1 : WittVector p S) * h

private theorem sub_teichmuller_coeff_zero (D : WittVector p S) :
    (-(D - WittVector.teichmuller p (D.coeff 0))).coeff 0 = 0 := by
  change WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
  rw [map_neg, map_sub]
  change -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]

private theorem pow_coeff_eq_zero2 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0)
    {n j : ℕ} (hj : j < n) : (E ^ n).coeff j = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    exact NSAux32.NSAddOnePow.Z.mul (fun i hi => ih hi) (fun i hi => by rwa [Nat.lt_one_iff.1 hi]) j hj

theorem truncate_mul_sumMem_eq [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * sumMemRangeSubOne n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) = 0 := by
    rw [← map_zero (WittVector.truncate n)]
    exact truncate_eq_truncate_iff_lt_coeff_eq.2 fun j hj => by
      rw [WittVector.zero_coeff]
      exact pow_coeff_eq_zero2 (sub_teichmuller_coeff_zero D) hj
  rw [mul_sumMem_eq_teichmuller, map_sub, hz, sub_zero]

theorem mul_sumMem_coeff_eq_teichmuller_coeff_zero [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ} (hj : j < n) :
    (D * sumMemRangeSubOne n D).coeff j = (WittVector.teichmuller p (D.coeff 0) ^ n).coeff j :=
  truncate_eq_truncate_iff_lt_coeff_eq.1 (truncate_mul_sumMem_eq n D) j hj

theorem map_sumMem_eq_sumMem {S' : Type} [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (sumMemRangeSubOne n D) = sumMemRangeSubOne n (WittVector.map f D) := by
  simp only [sumMemRangeSubOne, map_sum, map_mul, map_pow, map_sub, map_neg, map_one,
    WittVector.map_teichmuller, WittVector.map_coeff]

theorem truncate_sumMem_eq_truncate {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (sumMemRangeSubOne n D) = WittVector.truncate m (sumMemRangeSubOne n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := truncate_eq_truncate_iff_lt_coeff_eq.1 h 0 hm
  simp only [sumMemRangeSubOne, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem leCoeff_sub_one_sumMem {Φ : NSAux32.RFiltration S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : NSAux32.LeCoeffMemMulPow Φ 1 m D) : NSAux32.LeCoeffMemMulPow Φ ((n : ℤ) - 1) m (sumMemRangeSubOne n D) := by
  have ht : NSAux32.LeCoeffMemMulPow Φ 1 m (WittVector.teichmuller p (D.coeff 0)) :=
    NSAux32.LeCoeffMemMulPow.leCoeff_teichmuller (by simpa using hD 0 (Nat.zero_le _))
  have hs : NSAux32.LeCoeffMemMulPow Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.sub6
  refine NSAux32.LeCoeffMemMulPow.aux16 fun k hk => ?_
  have hk : k < n := Finset.mem_range.1 hk
  exact (((NSAux32.LeCoeffMemMulPow.one_one.sub6.pow k).mul (ht.pow (n - 1 - k))).mul (hs.pow k)).aux409 (by omega)

end ExplicitBounds2
