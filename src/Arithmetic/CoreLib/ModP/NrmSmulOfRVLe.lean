module

public import Arithmetic.CoreLib.ModP.DistCondProjSmulOfRV

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLam
open MetricCone

theorem projAbs_eq_projAbs {K : Type} [Field K] {W : FieldSystem K} {Γ : Type} [Fintype Γ] {x : (Omega → Γ) → W.M.F} (hx : Eqv x)
    {E E' : Omega → Γ} (hE : IsUniform E) (h6 : IsUniform E') : projAbsRenSmul (x E) = projAbsRenSmul (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 h6.1 (eqGt32 hE h6)
  rw [← hx g E hE, (projAbs_smul_eq_projAbs_and_smul_projAbs g _).1]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : Lam s n C₀ p)
  {T : TowerConstants2 W n s.lam s.invPow} {j : ℕ} (hj : j < n)
include h

omit [W.IsDense] in
theorem nrm_smul_ofRV_le {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) : nrm (s.eq24 • ofRV W E) ≤ s.lam * s.t := by
  rw [nrm_smul_eq_mul_nrm, h.eq_lam]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.le6])).2 h.zero_lt_lam.le
  rw [nrm_ofRV_pow_eq hE.1, hE.H, ZMod.card]
  exact h.logPowLePow

include hj
omit [W.IsDense] in
theorem nrm_le_mul {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) : nrm (upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  rw [nrm_smul_eq_mul_nrm]
  refine mul_le_mul h.lam_le_upperEnd_invPow.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.le6])).2 (zero_le_nrm _)
    (by linarith [h.zero_lt_lam])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.leIsUniformImpNrmPow j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.logRatio_le, h.le19, h.le6]

omit [W.IsDense] in
theorem nrm_le_mul_mul {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) : nrm (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.ltIsUniformImpNrmLe j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.zero_lt_lam]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.le6], by nlinarith [h.le19, h.le6]⟩

theorem aux17 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (h8 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (Omega → ZMod q) → W.M.F} {X : Omega → ZMod q} {X' : Omega → ZMod q'}
    (hS : Struct49 T j δ yo) (hP : OneOmegaImp T j δ (2 * q') yo) (hu : IsUniform (paired X X')) {E₀ : Omega → ZMod (p ^ n)}
    (h9 : IsUniform E₀) (h10 : prOf (fun ω => E₀ ω ≠ zModDefOmega _ (toInt X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (fn94 : nrm (projAbsRenSmul (condProj X' (ρ • yo X ⊞₂ s.eq24 • ofRV W (fn210 X (toInt X'))))) ≤ δ) :
    ∃ yh, EqvEqGt T j (5 * ε) yh ∧
      ∀ E, IsUniformEqGtAnd s E (toInt X') → dist (condProj X' (ρ • yo X ⊞₂ s.eq24 • ofRV W (fn210 X (toInt X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨x2, -, iX⟩ := isUniform_paired_iff_isUniform.1 hu
  obtain ⟨x3, x4⟩ := h.fn71 4
  obtain ⟨x5, x6⟩ := h.fn71 3
  have h11 : (1 : ℝ) ≤ ρ := hρ
  have h14 : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) h11
  have h15 : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have h16 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * s.t := mul_nonneg h.zero_lt_lam.le (by linarith [h.le6])
  have hlt' : s.lam * s.t ≤ ρ * (s.lam * s.t) := le_mul_of_one_le_left hlt h11
  have eqv : Eqv (existsOmegaImp s.eq24 ρ yo : (Omega → ZMod (p ^ n)) → W.M.F) := eqv_existsOmega_omega_imp s.eq24 ρ hS.eqv
  have up := isUniform_mul_existsOmega_omega hj hS.eqv hP (by linarith) s.eq24 ρ
  obtain ⟨E₁, h17, h18, h19⟩ := isUniform_and_indep_paired (V := zModDefOmega (p ^ n) (toInt X')) iX.symm (by tac4) h9
  replace h19 := h19.trans h10
  have d₁ := dist_condProj_smul_ofRV hj h hS (ρ := ρ) hq hP (by linarith [h.pow_le_pow_add_one]) (by linarith) x2 h17 h18.symm
    (h19.trans (by linarith))
  have hν : ∀ E : Omega → ZMod (p ^ n), IsUniform E → nrm (projAbsRenSmul (existsOmegaImp s.eq24 ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [projAbs_eq_projAbs eqv hE h17]
    refine (nrm_projAbs_le_nrm_projAbs _ _).trans ((add_le_add fn94 ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := low hj h hS h8 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE h6 => by
    refine (nrm_le_nrm_add_nrm _ _).trans ?_
    rw [nrm_smul_eq_mul_nrm]
    linarith [nrm_smul_ofRV_le (W := W) h h6, mul_le_mul_of_nonneg_left (nrm_le_mul_mul (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * upperEndToNNRealDefToNNGe s.invPow s.lam)
    (h.lam_le_upperEnd_invPow.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) h11)) up
    (fun E E' hE => by simpa only [mul_smul] using dist_smul_upperEnd_lam hj hS.eqv hP (by linarith) s.eq24 ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE h6 => by
      refine (nrm_le_nrm_add_nrm _ _).trans ?_
      rw [mul_smul, nrm_smul_eq_mul_nrm ρ]
      linarith [show nrm (s.lam.toNNReal • ofRV W E) ≤ _ from nrm_smul_ofRV_le h hE,
        mul_le_mul_of_nonneg_left (nrm_le_mul (T := T) h hj h6) ρ.coe_nonneg]) hν
  refine ⟨existsOmegaImp s.eq24 ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := imp2 h.le232 h.log_card_zMod_pow_le eqv up h17 hE.1
    ((prOf_le_prOf_add_prOf h19 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.mul_pow_le_one (ϱ := s.eq24) (by rw [h.eq_lam]; linarith [h.zero_lt_lam])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))

end CoreLib.ModP.NSLam
