import Arithmetic.CoreLib.ModP.BoxAddOne
import Arithmetic.CoreLib.ModP.IsUniformCoordOf2
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.Lemmas16
import Arithmetic.CoreLib.ModP.PredImpExistsIsRatAdd
import Arithmetic.CoreLib.ModP.ZModOnePowIsUniform

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.PosPath
variable [Arithmetic2.NSDef.Def2]
open MetricCone
variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}
namespace LeLamMulPowLe
variable {s : Sc} (h : Arithmetic2.NSDef.LeLamMulPowLe s)
include h
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.eq24 : (s.eq24 : ℝ) = s.lam := Real.coe_toNNReal _ h.zero_lt_lam.le
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.le_one2 : 0 < (Arithmetic2.NSDef.invPow s) ∧ (Arithmetic2.NSDef.invPow s) ≤ 1 := ⟨h.zero_lt_invPow 2, h.invPow_le_invPow (Nat.zero_le 2)⟩
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.logRatio_le : logRatio (Arithmetic2.NSDef.invPow s) ≤ (Arithmetic2.NSDef.invPow s) := by
  obtain ⟨h₀, h₁⟩ := h.le_one2
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end LeLamMulPowLe
def _root_.Arithmetic2.NSDef.Pred11 (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (Arithmetic2.NSDef.fn284 s) ^ 2
theorem _root_.Arithmetic2.NSDef.pred_toInt_coordOf_of_abs_one (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ k l, 1 ≤ k →
    Pred4 s n C₀ (toInt (coordOf (s.fn65 n C₀ k) l)) := by
  filter_upwards [Arithmetic2.NSDef.pred_toInt_of_abs_neZero n (C₀ := C₀) (by omega),
    Arithmetic2.NSDef.one_le_eqEq2 n (C₀ := C₀) (by omega)] with s x2 hb k l hk
  refine x2 _ _ (le_trans ?_ (le226 hb hk)) (isUniform_coordOf (s.le187 n C₀ k) l)
  simp [Sc.fn65]
theorem _root_.Arithmetic2.NSDef.nrm_le_one_of_abs_fact (n : ℕ)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p}
    (T : TowerConstants2 W n s.lam (Arithmetic2.NSDef.invPow s)), ∀ j ≤ n, ∀ E, IsUniform E → nrm (T.G j E) ≤ 1 := by
  filter_upwards [Arithmetic2.NSDef.leLam2,
    Arithmetic2.NSDef.mul_pow_mul_invPow_add_one_le n 0 0 (Arithmetic2.NSDef.le247 (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (zero_le_nrm _), (T.leIsUniformImpNrmPow j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * logRatio (Arithmetic2.NSDef.invPow s) ≤ j * (Arithmetic2.NSDef.invPowDefDef s) 2 := mul_le_mul_of_nonneg_left hs.logRatio_le (Nat.cast_nonneg _)
    _ ≤ n * (Arithmetic2.NSDef.invPowDefDef s) 1 := mul_le_mul hj' (hs.invPow_le_invPow one_le_two) (hs.zero_lt_invPow _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Arithmetic2.NSDef.invPowDefDef] using hn
variable (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic2.NSDef.mul_add_abs2 (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 3 * c + 10 ≤ Arithmetic2.NSDef.Def2.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ {q : ℕ} [NeZero q] (W : Omega → ZMod q) (u : A.M.F) (R D : ℝ),
    IsUniform W → Arithmetic2.NSDef.Pred11 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (Arithmetic2.NSDef.fn284 s) ^ 2 + 1) (D + s.lam ^ C') ∧ nrm v ≤ nrm u + s.lam * (Arithmetic2.NSDef.fn284 s) / 20 + 2 ∧
      AlmostAll (s.lamInvPow 1) fun p : PrimeWindow C₀ s.J => dist (A.pushforwardEqRes p.1 v) (A.pushforwardEqRes p.1 u ⊞₂ s.eq24 • ofRV (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, x2, hF⟩ := Arithmetic2.NSDef.abs8 hA 1 (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  obtain ⟨C₂, x3, x4⟩ := Arithmetic2.NSDef.isRat_add_add_abs hA h₀ (c + 2) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic2.NSDef.leLam2,
    hF,
    x4,
    Arithmetic2.NSDef.mul_lam_pow_le 1 (C₁ + 1) (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))] with s hs hF x4 tendstoAtTop q _ W u R D hW hq hu hR hD
  clear h6 x2 x3
  have hH : 400 * H W ≤ (Arithmetic2.NSDef.fn284 s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, x5, h8⟩ := hF W hW.1 (by linarith [zero_le24 W])
  have h9 := x5.smul hA s.eq24
  rw [hs.eq24, ← pow_succ'] at h9
  have hl := hs.zero_lt_lam
  have ht := hs.zero_lt
  obtain ⟨v, fn94, imp2, red⟩ := x4 u _ _ _ _ _ hu h9 (hR.trans (hs.pow_le_pow4 (by omega)))
    (by linarith [hs.mul_lam_mul_pow_le_lam_pow, hs.pow_le_pow4 (show 2 ≤ c + 2 by omega), show 0 < s.lam * (Arithmetic2.NSDef.fn284 s) ^ 2 by positivity])
    (hD.trans (hs.le_pow19)) (by linarith [hs.le_pow19])
  refine ⟨v, fn94.mono le_rfl ?_, ?_, red.mono (hs.lamInv_le_lamInv (by omega)) fun p hp => ?_⟩
  · linarith [hs.pow_add_pow_le3 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have h10 : nrm (ofRV A.toFieldSystem W) ≤ (Arithmetic2.NSDef.fn284 s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [nrm_ofRV_pow_eq hW.1]; linarith) (by positivity) |>.2
    have h11 : nrm (s.eq24 • F) ≤ s.lam * ((Arithmetic2.NSDef.fn284 s) / 20 + s.lamInvPow 1) := by
      rw [nrm_smul_eq_mul_nrm, hs.eq24]
      gcongr
      linarith [nrm_le_nrm_add_dist F (ofRV A.toFieldSystem W)]
    linarith [nrm_le_nrm_add_dist v (u ⊞₂ s.eq24 • F), nrm_le_nrm_add_nrm u (s.eq24 • F), hs.lamInv_le_one (c + 2), hs.lam_mul_lamInv_one_eq_one]
  · have h14 : dist (A.pushforwardEqRes p.1 (s.eq24 • F)) (s.eq24 • ofRV (A.res p.1) W) ≤ 1 := by
      rw [GlobalSystem.pushforwardEq_smul_eq_smul, MetricCone.dist_smul_eq_mul_dist, hs.eq24, ← pushforwardEq_ofRV_tow058570_eq p.1 hW.1, ← hs.lam_mul_lamInv_one_eq_one]
      gcongr
      exact (pushforwardEq p.1 _ _).trans h8
    have := dist_dist2 (A.pushforwardEqRes p.1 u) (A.pushforwardEqRes p.1 (s.eq24 • F)) (A.pushforwardEqRes p.1 u) (s.eq24 • ofRV (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.pushforwardEqRes p.1 v) (A.pushforwardEqRes p.1 u ⊞₂ A.pushforwardEqRes p.1 (s.eq24 • F))
      (A.pushforwardEqRes p.1 u ⊞₂ s.eq24 • ofRV (A.res p.1) W), hs.lamInv_le_one (c + 2)]
end CoreLib.ModP.PosPath
