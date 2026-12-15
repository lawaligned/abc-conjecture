import Arithmetic.CoreLib.ModP.PushforwardEqAverageEqPushforwardEq
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.Lemmas5
import Arithmetic.CoreLib.ModP.ZeroEqEqCondProjCoordsOn
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.Lift
variable [Arithmetic2.NSDef.Def2]
open MetricCone
variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {C₀ : ℕ}
theorem _root_.Arithmetic2.NSDef.abs9 (hA : Struct65 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 6 * c + 27 ≤ Arithmetic2.NSDef.Def2.be) : ∃ C' : ℕ, C' = 6 * c + 27 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset CoordIdx) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (coordsOn I) ≤ (Arithmetic2.NSDef.fn284 s) ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * (Arithmetic2.NSDef.fn284 s) ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      nrm w ≤ ∑ v, nrm (y v) + 2 * s.lam * √(H (coordsOn I)) + 8 ∧
      AlmostAll (s.lamInvPow c) fun p : PrimeWindow C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.pushforwardEqRes p.1 w) (eqGt5 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (zeroDefGe v : ℤ)) yb 6 ⊞₂
          θ • leSubTopDef (A.res p.1) I) ≤ ∑ v, dist (A.pushforwardEqRes p.1 (y v)) (yb v) + 15) := by
  obtain ⟨C₁, x2, absEqZeroAdd⟩ := Arithmetic2.NSDef.eq_abs2 hA h₀ (c + 3) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  obtain ⟨C₂, x3, neg⟩ := Arithmetic2.NSDef.abs7 hA (c + 3) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  obtain ⟨C₃, x4, box⟩ := Arithmetic2.NSDef.isRat_add_add_abs hA h₀ (c + 3) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [absEqZeroAdd,
    neg,
    box,
    Arithmetic2.NSDef.le_lam 18 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.mul_pow_le_lam 1 2 (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.mul_lam_pow_le 2 m (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le269 2 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.mul_lam_pow_mul_lamInv_add_one 2 1 (c + 1) (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.mul_lam_pow_mul_lamInv_add_one 2 0 c (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and] with s absEqZeroAdd neg box hl x5 hm tendstoAtTop h8 h9 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  clear h6 x2 x3 x4
  have h1 : 1 ≤ s.lam := by linarith
  have powerOf : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h10 : ∀ a, s.lamInvPow a ≤ 1 := fun a => by simpa [Sc.lamInvPow] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have optionEqAddBoolFin : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul tendstoAtTop tendstoAtTop (by norm_num) (by linarith)]
  obtain ⟨h, rat, h11, h14⟩ := absEqZeroAdd y R D hy (hR.trans (powerOf (by omega))) hD
  obtain ⟨n₀, x6, dist_le_mul5⟩ := neg I hI
  have h15 : IsRat d (θ • n₀) (2 * s.lam * (Arithmetic2.NSDef.fn284 s) ^ 2) (2 * s.lam ^ m) := by
    refine (x6.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have h16 : dist (θ • n₀) (θ • leSubTopDef A.toFieldSystem I) ≤ 1 := by
    rw [MetricCone.dist_smul_eq_mul_dist]
    rw [pow_one] at h8
    exact le_trans (by gcongr) (h8.trans (h10 _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨powerOf (by omega), powerOf (by omega), by positivity⟩
  obtain ⟨w, x7, x8, x9⟩ := box h (θ • n₀) _ _ _ _ rat h15
    (by linarith [step c, powerOf (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, powerOf (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, x7.mono (by linarith) (by linarith [step m]), ?_, (h14.eq_gt_and x9).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have h17 : nrm (leSubTopDef A.toFieldSystem I) = √(H (coordsOn I)) := by
      rw [← (pred_leSub_and_nrm (W := A.toFieldSystem) I).2, Real.sqrt_sq (zero_le_nrm _)]
    have h18 : nrm (θ • leSubTopDef A.toFieldSystem I) ≤ 2 * s.lam * √(H (coordsOn I)) := by
      rw [nrm_smul_eq_mul_nrm, h17]
      gcongr
    have := dist_dist2 h (θ • n₀) 0 0
    rw [zero_eq] at this
    unfold nrm at h11 h18 ⊢
    linarith [dist_triangle w (h ⊞₂ θ • n₀) 0, dist_triangle (θ • n₀) (θ • leSubTopDef A.toFieldSystem I) 0, h10 (c + 3)]
  · rw [pow_zero, mul_one] at h9
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (pushforwardEq p.1 _ _).trans h16
    rw [GlobalSystem.pushforwardEq_smul_eq_smul p.1 θ (leSubTopDef _ I), pushforwardEq_leSub_tow058570_eq] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((dist_dist2 _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [h10 (c + 3)]
end CoreLib.ModP.Lift
