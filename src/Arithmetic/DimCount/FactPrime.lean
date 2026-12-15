import Arithmetic.DimCount.WeightEqGtMul
import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

open MvPolynomial CoreLib.JetTheory.Jet

namespace Arithmetic2.DimCount

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem weight_varT_constDep_add (b : Mon (constDep 2 (m + 1))) :
    Finsupp.weight (fun v : VarT (constDep 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ fn94
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) fn94]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem genPt_constDep_add_one {u : VarT (constDep 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (hle : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (genPt p (constDep 2 (m + 1)) K 1).coeff j ∈ (NSAux32.eqCarrierEqAbsMem K u).F (c j) := by
  simp only [genPt, WittVector.coeff_mk]
  split_ifs with hj
  · exact NSAux32.monotone_eqCarrier4 u (hle j hj) (NSAux32.mem_eqCarrier u _)
  · exact zero_mem _

private theorem leCoeff_eqCarrier_zero_succ_pos [Fact p.Prime] (e : ℕ) {u : VarT (constDep 2 (m + 1)) → ℤ} {δ : ℤ}
    (hδ : 0 ≤ δ)
    (hle : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ δ * (p : ℤ) ^ j) :
    NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K u) (u ⟨(0, 0), Nat.succ_pos m⟩ + e * δ) m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : Alg K (constDep 2 (m + 1))) *
        NSAux32.eqGtEq p (genPt p (constDep 2 (m + 1)) K 0).coeff ^ e) :=
  have l2 : NSAux32.LeCoeffMemMulPow (NSAux32.eqCarrierEqAbsMem K u) δ m (NSAux32.eqGtEq p (genPt p (constDep 2 (m + 1)) K 0).coeff) :=
    fun j _ => eqGt_genPt_coeff_mem 0 (c := fun j => δ * (p : ℤ) ^ j) (by simpa using hδ) hle j
  (NSAux32.LeCoeffMemMulPow.leCoeff_teichmuller (NSAux32.mem_eqCarrier u _)).mul (l2.pow e)

private theorem weight_le_weight4 [Fact p.Prime] (e : ℕ) {u ω : VarT (constDep 2 (m + 1)) → ℤ}
    (h6 : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : Alg K (constDep 2 (m + 1))) *
        NSAux32.eqGtEq p (genPt p (constDep 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (NSAux32.eqCarrierEqAbsMem K u).F (ω ⟨(0, j), hj⟩))
    (h9 : ∀ j (hj : j < m + 1),
      (genPt p (constDep 2 (m + 1)) K 1).coeff j ∈ (NSAux32.eqCarrierEqAbsMem K u).F (ω ⟨(1, j), hj⟩))
    (a : Mon (constDep 2 (m + 1))) :
    ∀ b ∈ (fn282 p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [fn282, NSEq13.genPt_dep_coeff_eq (dep := constDep 2 (m + 1)) (l := 0) (Nat.succ_pos m)]
  refine weight_le_weight3 (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact h6 j hj
  · exact h9 j hj

private theorem mul_zero_succ_pos_le [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : Mon (constDep 2 (m + 1))) :
    ∀ b ∈ (fn282 p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * pdeg p a 0 := by
  intro b hb
  let u : VarT (constDep 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have h6 := leCoeff_eqCarrier_zero_succ_pos (p := p) (K := K) e (u := u) le_rfl fun j _ h9 => by
    simp [u, h9.ne']
  have h8 := weight_le_weight4 (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using h6 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        genPt_constDep_add_one (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [weight_eq_gt_mul3, weight_eq_gt_mul3, weight_varT_constDep_add] at h8

private theorem mul_pdeg_one_le [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : Mon (constDep 2 (m + 1))) :
    ∀ b ∈ (fn282 p K m e (monomial a 1)).support, s * pdeg p b 1 ≤ s * pdeg p a 1 := by
  intro b hb
  let u : VarT (constDep 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have h6 := leCoeff_eqCarrier_zero_succ_pos (p := p) (K := K) e (u := u) le_rfl fun j _ _ => by simp [u]
  have h8 := weight_le_weight4 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using h6 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using genPt_constDep_add_one (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [weight_eq_gt_mul3, weight_eq_gt_mul3] at h8

private theorem pdeg_zero_le_mul [Fact p.Prime] (a : Mon (constDep 2 (m + 1))) :
    ∀ b ∈ (fn282 p K m 1 (monomial a 1)).support, pdeg p b 0 ≤ 2 * pdeg p a 0 := by
  intro b hb
  let u : VarT (constDep 2 (m + 1)) → ℤ := fun v => ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have h6 := leCoeff_eqCarrier_zero_succ_pos (p := p) (K := K) 1 (u := u) zero_le_one fun j _ _ => by simp [u]
  have h8 := weight_le_weight4 (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by simpa [u] using h6 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        genPt_constDep_add_one (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [weight_eq_gt_mul3, NSAux32.weight_eq_eq_weight] at h8
  unfold pdeg
  exact_mod_cast h8

private theorem weightVar_le_weightVar [Fact p.Prime] [CharP K p] (e : ℕ) (a : Mon (constDep 2 (m + 1))) :
    ∀ b ∈ (fn282 p K m e (monomial a 1)).support, weightVarTConstDep p m b ≤ weightVarTConstDep p m a := by
  intro b hb
  let u : VarT (constDep 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := NSAux32.monotone_eqCarrier4 (R := K) u
  have l2 : NSAux32.LeCoeffMemAddMul (NSAux32.eqCarrierEqAbsMem K u) 0 m (NSAux32.eqGtEq p (genPt p (constDep 2 (m + 1)) K 0).coeff) :=
    fun j _ => by
      simpa using eqGt_genPt_coeff_mem (dep := constDep 2 (m + 1)) 0 (c := fun j => j * (p : ℤ) ^ j)
        (by simp) (fun j hj _ => by simp [u]) j
  have l3 : NSAux32.LeCoeffMemAddMul (NSAux32.eqCarrierEqAbsMem K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : Alg K (constDep 2 (m + 1)))) :=
    NSAux32.LeCoeffMemMulPow.toR hm
      (NSAux32.LeCoeffMemMulPow.leCoeff_teichmuller (by simpa [u] using NSAux32.mem_eqCarrier (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have h6 := NSAux32.LeCoeffMemAddMul.mul hm l3 (NSAux32.LeCoeffMemAddMul.pow hm l2 e)
  have h8 := weight_le_weight4 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using h6 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => genPt_constDep_add_one (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [NSAux32.weight_eq_eq_weight, NSAux32.weight_eq_eq_weight] at h8
  exact_mod_cast h8

theorem factPrime58 : FactPrimeFieldCharPMon := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, weightVar_le_weightVar e a b hb⟩, fun b hb => ?_⟩
  · have hle := mul_zero_succ_pos_le 1 e a b hb
    have x2 := mul_zero_succ_pos_le (-1) e a b hb
    omega
  · have hle := mul_pdeg_one_le 1 e a b hb
    have x2 := mul_pdeg_one_le (-1) e a b hb
    omega
  ·
    have x2 := mul_zero_succ_pos_le (-1) 1 a b hb
    have x3 := pdeg_zero_le_mul a b hb
    omega

end Arithmetic2.DimCount
