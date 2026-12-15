module

public import Arithmetic.CoreLib.ModP.BoxAddOne
public import Arithmetic.CoreLib.ModP.IsUniformCoordOf2
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.PosPath
open MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}

namespace LeLamMulPowLe
variable {s : Sc} (h : LeLamMulPowLe s)
include h
theorem eq24 : (s.eq24 : ℝ) = s.lam := Real.coe_toNNReal _ h.zero_lt_lam.le
theorem fn258 (r : ℕ) : (s.fn258 r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_pos h.zero_lt r).le
theorem le_one2 : 0 < s.invPow ∧ s.invPow ≤ 1 := ⟨h.zero_lt_invPow 2, h.invPow_le_invPow (Nat.zero_le 2)⟩
theorem upperEnd_invPow_lam_le_mul_lam : (upperEndToNNRealDefToNNGe s.invPow s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.le_one2
  have := h.zero_lt_lam
  rw [upperEndToNNRealDefToNNGe, upperEnd, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem logRatio_le : logRatio s.invPow ≤ s.invPow := by
  obtain ⟨h₀, h₁⟩ := h.le_one2
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end LeLamMulPowLe

def Pred11 (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem pred42 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in abs5, ∀ k ≤ 2 * n + 51, Pred11 s (s.fn65 n C₀ k) :=
  mul_log_eqEq_pow n (by omega) _
theorem le257 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
theorem one_le12 (n j : ℕ) : 1 ≤ ex n j := by unfold ex; omega
theorem le226 {s : Sc} (h : 1 ≤ s.eqEq16 n C₀) {k k' : ℕ} (hk : k ≤ k') : s.fn65 n C₀ k ≤ s.fn65 n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2
theorem pred_toInt_coordOf_of_abs_one (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in abs5, ∀ k l, 1 ≤ k →
    Pred4 s n C₀ (toInt (coordOf (s.fn65 n C₀ k) l)) := by
  filter_upwards [pred_toInt_of_abs_neZero n (C₀ := C₀) (by omega), one_le_eqEq n (C₀ := C₀) (by omega)] with s x2 hb k l hk
  refine x2 _ _ (le_trans ?_ (le226 hb hk)) (isUniform_coordOf (s.le187 n C₀ k) l)
  simp [Sc.fn65]
theorem zMod_one_pow_isUniform (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in abs5, ∀ k l, 1 ≤ k → ∀ p : PrimeWindow C₀ s.J,
    ∃ E : Omega → ZMod ((p.1 : ℕ) ^ n), IsUniformEqGtAnd s E (toInt (coordOf (s.fn65 n C₀ k) l)) := by
  filter_upwards [pred_toInt_coordOf_of_abs_one n h₀, Pred4.hat] with s x2 hat k l hk using hat (x2 k l hk)
theorem nrm_le_one_of_abs_fact (n : ℕ) : ∀ᶠ s : Sc in abs5, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p}
    (T : TowerConstants2 W n s.lam s.invPow), ∀ j ≤ n, ∀ E, IsUniform E → nrm (T.G j E) ≤ 1 := by
  filter_upwards [leLam2, mul_pow_mul_invPow_add_one_le n 0 0] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (zero_le_nrm _), (T.leIsUniformImpNrmPow j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * logRatio s.invPow ≤ j * s.invPowDefDef 2 := mul_le_mul_of_nonneg_left hs.logRatio_le (Nat.cast_nonneg _)
    _ ≤ n * s.invPowDefDef 1 := mul_le_mul hj' (hs.invPow_le_invPow one_le_two) (hs.zero_lt_invPow _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.invPowDefDef] using hn

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X]
omit [Convexity X] in
theorem nrm_le_nrm_add_dist (x y : X) : nrm x ≤ nrm y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)
theorem nrm_le_nrm_add_nrm (x y : X) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by simpa [nrm] using dist_dist2 x y 0 0
variable [MulAction Ren X] [IsIsometricSMul Ren X] [SMulCommClass Ren ℝ≥0 X]
theorem dependsOnRV_condProj {Γ : Type} (Z : Omega → Γ) (u : X) : DependsOnRV Z (condProj Z u) := (proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and Z).1 (zeroZero_abs_dependsOnRV_and Z).2 u).1
theorem dependsOnRV_zero {Γ : Type} (Z : Omega → Γ) : DependsOnRV Z (0 : X) := fun g _ => smul_zero_eq_zero3 g
end Cone

variable (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem mul_add_abs2 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ {q : ℕ} [NeZero q] (W : Omega → ZMod q) (u : A.M.F) (R D : ℝ),
    IsUniform W → Pred11 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ nrm v ≤ nrm u + s.lam * s.t / 20 + 2 ∧
      AlmostAll (s.lamInvPow 1) fun p : PrimeWindow C₀ s.J => dist (A.pushforwardEqRes p.1 v) (A.pushforwardEqRes p.1 u ⊞₂ s.eq24 • ofRV (A.res p.1) W) ≤ 2 := by
  obtain ⟨C₁, hF⟩ := abs8 hA 1
  obtain ⟨C₂, x3⟩ := isRat_add_add_abs hA h₀ (c + 2)
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [leLam2, hF, x3, mul_lam_pow_le 1 (C₁ + 1)] with s hs hF x3 tendstoAtTop q _ W u R D hW hq hu hR hD
  have hH : 400 * H W ≤ s.t ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, x4, h6⟩ := hF W hW.1 (by linarith [zero_le24 W])
  have h8 := x4.smul hA s.eq24
  rw [hs.eq24, ← pow_succ'] at h8
  have hl := hs.zero_lt_lam
  have ht := hs.zero_lt
  obtain ⟨v, fn94, imp2, red⟩ := x3 u _ _ _ _ _ hu h8 (hR.trans (hs.pow_le_pow4 (by omega)))
    (by linarith [hs.mul_lam_mul_pow_le_lam_pow, hs.pow_le_pow4 (show 2 ≤ c + 2 by omega), show 0 < s.lam * s.t ^ 2 by positivity])
    (hD.trans (hs.le_pow19)) (by linarith [hs.le_pow19])
  refine ⟨v, fn94.mono le_rfl ?_, ?_, red.mono (hs.lamInv_le_lamInv (by omega)) fun p hp => ?_⟩
  · linarith [hs.pow_add_pow_le3 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have h9 : nrm (ofRV A.toFieldSystem W) ≤ s.t / 20 :=
      abs_le_of_sq_le_sq' (by rw [nrm_ofRV_pow_eq hW.1]; linarith) (by positivity) |>.2
    have h10 : nrm (s.eq24 • F) ≤ s.lam * (s.t / 20 + s.lamInvPow 1) := by
      rw [nrm_smul_eq_mul_nrm, hs.eq24]
      gcongr
      linarith [nrm_le_nrm_add_dist F (ofRV A.toFieldSystem W)]
    linarith [nrm_le_nrm_add_dist v (u ⊞₂ s.eq24 • F), nrm_le_nrm_add_nrm u (s.eq24 • F), hs.lamInv_le_one (c + 2), hs.lam_mul_lamInv_one_eq_one]
  · have h11 : dist (A.pushforwardEqRes p.1 (s.eq24 • F)) (s.eq24 • ofRV (A.res p.1) W) ≤ 1 := by
      rw [GlobalSystem.pushforwardEq_smul_eq_smul, MetricCone.dist_smul_eq_mul_dist, hs.eq24, ← pushforwardEq_ofRV_tow058570_eq p.1 hW.1, ← hs.lam_mul_lamInv_one_eq_one]
      gcongr
      exact (pushforwardEq p.1 _ _).trans h6
    have := dist_dist2 (A.pushforwardEqRes p.1 u) (A.pushforwardEqRes p.1 (s.eq24 • F)) (A.pushforwardEqRes p.1 u) (s.eq24 • ofRV (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.pushforwardEqRes p.1 v) (A.pushforwardEqRes p.1 u ⊞₂ A.pushforwardEqRes p.1 (s.eq24 • F))
      (A.pushforwardEqRes p.1 u ⊞₂ s.eq24 • ofRV (A.res p.1) W), hs.lamInv_le_one (c + 2)]

theorem isRat_lam_pow_add_of_exists_abs (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) {Γ : Type} (Z : Omega → Γ)
    {q : ℕ} [NeZero q] (W : Omega → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → IsUniform W → Pred11 s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ AlmostAll (2 * s.lamInvPow 1) fun p =>
      dist (A.pushforwardEqRes p.1 w) ((𝒮 p).fn271 (condProj Z (s.fn258 r • yo p ⊞₂ s.eq24 • ofRV (𝒮 p).W W))) ≤
        s.t ^ r * dist (A.pushforwardEqRes p.1 y) ((𝒮 p).fn271 (yo p)) + 3 := by
  obtain ⟨C₁, x3⟩ := mul_add_abs2 hA h₀ (k + 1)
  obtain ⟨C₂, x4⟩ := add_and_abs (n := n) hA h₀ (k + 1)
  refine ⟨c + C₁ + C₂ + 2, ?_⟩
  filter_upwards [leLam2, x3, x4, mul_pow_le_lam 4 r, mul_lam_pow_le 1 (c + C₁ + 2)]
    with s hs x3 x4 hr tendstoAtTop 𝒮 Γ Z q _ W y yo eqGt5 hW hq hy
  have h6 := hy.smul hA (s.fn258 r)
  rw [hs.fn258] at h6
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.zero_lt_lam m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.mul_lam_mul_pow_le_lam_pow, hs.pow_le_pow4 (show 2 ≤ k + 1 by omega), hs.mul_lam_pow_le_lam_pow (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have h8 : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.pow_le_pow4 (show c + 1 ≤ c + C₁ + 1 by omega), hs.mul_lam_pow_le_lam_pow (show C₁ < c + C₁ + 1 by omega),
      hs.one_le_pow_one2 (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.pow_le_pow4 (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.zero_lt_lam (pow_pos hs.zero_lt 2)
  obtain ⟨v, fn94, -, x5⟩ := x3 W _ _ _ hW hq h6 (by linarith) (by linarith [hs.one_le_pow_one2 C₁])
  obtain ⟨w, hw, -, x6⟩ := x4 𝒮 Z v _ _ (fun p => s.fn258 r • yo p ⊞₂ s.eq24 • ofRV (𝒮 p).W W) eqGt5 fn94 (by linarith)
    (by linarith [hs.le_mul_pow3])
  refine ⟨w, hw.mono hrange ?_, (x5.eq_gt_and x6).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left h8 _).trans (hs.pow_add_pow_le3 (by omega) (by omega))
  · linarith [hs.lamInv_le_lamInv (show 1 ≤ k + 1 by omega)]
  · have := dist_dist2 (A.pushforwardEqRes p.1 (s.fn258 r • y)) (s.eq24 • ofRV (A.res p.1) W) (s.fn258 r • (𝒮 p).fn271 (yo p))
      (s.eq24 • ofRV (A.res p.1) W)
    rw [dist_self, GlobalSystem.pushforwardEq_smul_eq_smul, MetricCone.dist_smul_eq_mul_dist, hs.fn258, ← GlobalSystem.pushforwardEq_smul_eq_smul] at this
    have h9 : (𝒮 p).fn271 (s.fn258 r • yo p ⊞₂ s.eq24 • ofRV (𝒮 p).W W) =
        s.fn258 r • (𝒮 p).fn271 (yo p) ⊞₂ s.eq24 • ofRV (A.res p.1) W := by
      rw [Struct63.eq539, Struct63.smul_eq_smul43, Struct63.smul_eq_smul43, Struct63.ofRV_eq_ofRV2 _ hW.1]
    have h₂ := hp.2
    rw [h9] at h₂
    linarith [hp.1, hs.lamInv_le_one (k + 1), dist_triangle (A.pushforwardEqRes p.1 v)
      (A.pushforwardEqRes p.1 (s.fn258 r • y) ⊞₂ s.eq24 • ofRV (A.res p.1) W) (s.fn258 r • (𝒮 p).fn271 (yo p) ⊞₂ s.eq24 • ofRV (A.res p.1) W)]

end CoreLib.ModP.PosPath
