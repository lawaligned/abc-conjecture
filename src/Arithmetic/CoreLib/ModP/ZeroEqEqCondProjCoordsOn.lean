module

public import Arithmetic.CoreLib.ModP.PushforwardEqAverageEqPushforwardEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.Lift
open MetricCone

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem coordsOn_eq_log_add : H (coordsOn B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have isUniform := B.isUniform h h'
  rw [← le_antisymm (le199 (isUniform_coordsOn _).1 (B.factorsThru_coordsOn h h').1) (le199 isUniform.1 (B.factorsThru_coordsOn h h').2), isUniform.H,
    Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (NeZero.ne _) (NeZero.ne _)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense]
theorem zeroEq_eq_condProj_coordsOn (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : DependsOnRV (paired B.X B.Y) z) : zeroEqGtEq θ B z =
    condProj (coordsOn B.I) (eqGt5 p (fun v => (zeroDefGe v : ℤ)) (fun v => B.g (zeroDefGe v) • z) 6 ⊞₂ θ • leSubTopDef W B.I) := by
  have label : ∀ v, DependsOnRV (coordsOn B.I) (B.g v • z) := fun v =>
    ((hz.mono (B.factorsThru_coordsOn h h').1).smul (B.g v)).mono fun ω ω' e => (B.eq_gt_eq_gt2 v).inv2.2 ω ω' e
  have fix : DependsOnRV (coordsOn B.I) (eqGt5 p (fun v => (zeroDefGe v : ℤ)) (fun v => B.g (zeroDefGe v) • z) 6) := fun g hg => by
    rw [smul_eqGt_eq_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp)]
    exact congrArg (eqGt5 p _ · 6) (funext fun v => label _ g hg)
  rw [zeroEqGtEq, zero_eq_zero11 (B := Struct4.oneEq B.I) (T := coordsOn B.I) rfl fix, Struct4.sub6, Struct4.oneEq, one_smul]
end Shadow

theorem nrm_condProj_le_nrm {K : Type} [Field K] {W : FieldSystem K} {Γ : Type} (Z : Omega → Γ) (u : W.M.F) :
    nrm (condProj Z u) ≤ nrm u := by
  have cc := (zeroZero_abs_dependsOnRV_and (X := W.M.F) Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2
  have := (Convexity.lipschitzWith_one_proj cc).dist_le_mul u 0
  rwa [Convexity.proj_eq3 cc (zeroZero_abs_dependsOnRV_and Z).1.zero, NNReal.coe_one, one_mul] at this

theorem mulSub_invPow_lam_le {s : Sc} (h : 0 ≤ s.lam) : (mulSubDiv s.invPow s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.invPow := sq_nonneg _
  rw [mulSubDiv, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {C₀ : ℕ}

theorem abs9 (hA : Struct65 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset CoordIdx) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (coordsOn I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      nrm w ≤ ∑ v, nrm (y v) + 2 * s.lam * √(H (coordsOn I)) + 8 ∧
      AlmostAll (s.lamInvPow c) fun p : PrimeWindow C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.pushforwardEqRes p.1 w) (eqGt5 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (zeroDefGe v : ℤ)) yb 6 ⊞₂
          θ • leSubTopDef (A.res p.1) I) ≤ ∑ v, dist (A.pushforwardEqRes p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, absEqZeroAdd⟩ := eq_abs2 hA h₀ (c + 3)
  obtain ⟨C₂, neg⟩ := abs7 hA (c + 3)
  obtain ⟨C₃, box⟩ := isRat_add_add_abs hA h₀ (c + 3)
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, ?_⟩
  filter_upwards [absEqZeroAdd, neg, box, le_lam 18, mul_pow_le_lam 1 2, mul_lam_pow_le 2 m, le269 2, mul_lam_pow_mul_lamInv_add_one 2 1 (c + 1), mul_lam_pow_mul_lamInv_add_one 2 0 c,
    zero_lt_invPow_and_antitone_invPow_and] with s absEqZeroAdd neg box hl x2 hm tendstoAtTop h6 h8 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  have h1 : 1 ≤ s.lam := by linarith
  have powerOf : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h9 : ∀ a, s.lamInvPow a ≤ 1 := fun a => by simpa [Sc.lamInvPow] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have optionEqAddBoolFin : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul tendstoAtTop tendstoAtTop (by norm_num) (by linarith)]
  obtain ⟨h, rat, h10, h11⟩ := absEqZeroAdd y R D hy (hR.trans (powerOf (by omega))) hD
  obtain ⟨n₀, x3, dist_le_mul5⟩ := neg I hI
  have h14 : IsRat d (θ • n₀) (2 * s.lam * s.t ^ 2) (2 * s.lam ^ m) := by
    refine (x3.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have h15 : dist (θ • n₀) (θ • leSubTopDef A.toFieldSystem I) ≤ 1 := by
    rw [MetricCone.dist_smul_eq_mul_dist]
    rw [pow_one] at h6
    exact le_trans (by gcongr) (h6.trans (h9 _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨powerOf (by omega), powerOf (by omega), by positivity⟩
  obtain ⟨w, x4, x5, x6⟩ := box h (θ • n₀) _ _ _ _ rat h14
    (by linarith [step c, powerOf (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, powerOf (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, x4.mono (by linarith) (by linarith [step m]), ?_, (h11.eq_gt_and x6).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have h16 : nrm (leSubTopDef A.toFieldSystem I) = √(H (coordsOn I)) := by
      rw [← (pred_leSub_and_nrm (W := A.toFieldSystem) I).2, Real.sqrt_sq (zero_le_nrm _)]
    have h17 : nrm (θ • leSubTopDef A.toFieldSystem I) ≤ 2 * s.lam * √(H (coordsOn I)) := by
      rw [nrm_smul_eq_mul_nrm, h16]
      gcongr
    have := dist_dist2 h (θ • n₀) 0 0
    rw [zero_eq] at this
    unfold nrm at h10 h17 ⊢
    linarith [dist_triangle w (h ⊞₂ θ • n₀) 0, dist_triangle (θ • n₀) (θ • leSubTopDef A.toFieldSystem I) 0, h9 (c + 3)]
  · rw [pow_zero, mul_one] at h8
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (pushforwardEq p.1 _ _).trans h15
    rw [GlobalSystem.pushforwardEq_smul_eq_smul p.1 θ (leSubTopDef _ I), pushforwardEq_leSub_tow058570_eq] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((dist_dist2 _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [h9 (c + 3)]

end CoreLib.ModP.Lift
