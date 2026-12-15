import Arithmetic.ExplicitBounds.FinsetPrimesMem.FinsetPrimesMem

open scoped NNReal
noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone

private lemma binEntropy_le_mul_log {q : ℝ} (h6 : q < 1) :
    Real.binEntropy q ≤ q * (Real.log q⁻¹ + 1) := by
  have h8 : 0 < 1 - q := sub_pos.2 h6
  have h : (1 - q) * Real.log (1 - q)⁻¹ ≤ q :=
    calc (1 - q) * Real.log (1 - q)⁻¹ ≤ (1 - q) * ((1 - q)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h8)) h8.le
      _ = q := by rw [mul_sub, mul_inv_cancel₀ h8.ne']; ring
  rw [Real.binEntropy]
  linarith

def GlobalSystemDegreeFnFinsetPrimesPowDivImp : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n)
  (b C : ℕ) (J t : ℝ), PowDivLe S b J t → LogLeAnd n b C S.field105 J t →
  S.mulThresholdAdd ≤ 5 * J ^ 5 ∧ S.sqrtMulField ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.mulLamMul p ≤ S.lam / t ^ 6

theorem globalSystem54 : GlobalSystemDegreeFnFinsetPrimesPowDivImp := by
  intro A d n S b C J t hS hL
  have tendstoAtTop : (20 : ℝ) ≤ J := hL.le12
  have h6 : (0 : ℝ) ≤ J := by linarith
  have ht : (20 : ℝ) ≤ t := by linarith [hL.leAndMul.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h8 : (1 : ℝ) ≤ t := by linarith
  have h9 : t ^ 500 ≤ J := by
    have hb := hL.le16
    exact (pow_le_pow_right₀ h8 (by omega)).trans hL.powMulAddLe
  have h10 : t ^ 2 ≤ J := (pow_le_pow_right₀ h8 (by norm_num)).trans h9
  set w : ℝ := J ^ (1 / 24 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have h11 : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h6]; norm_num
  have h14 : J ^ (1 / 4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h6]; norm_num
  have h15 : J ^ (-7 / 8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h6, ← Real.rpow_neg h6]; norm_num
  have h16 : J ^ (-1 / 3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h6, ← Real.rpow_neg h6]; norm_num
  have hR : (S.field9 : ℝ) ≤ w ^ 6 := by
    rw [hS.field9, ← h14]; exact Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  ·
    have h17 : (S.field9 : ℝ) ^ 2 ≤ J :=
      calc (S.field9 : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := by gcongr
        _ ≤ w ^ 24 := by rw [← pow_mul]; exact pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := h11
    have hc : S.field105 * (S.field9 : ℝ) ^ 2 ≤ J ^ 2 :=
      calc S.field105 * (S.field9 : ℝ) ^ 2 ≤ t ^ 2 * (S.field9 : ℝ) ^ 2 := by
            gcongr; exact hS.field105
        _ ≤ J * J := by gcongr
        _ = J ^ 2 := by ring
    rw [FinsetPrimesMem.mulThresholdAdd, hS.threshold, hS.η, inv_pow, div_inv_eq_mul]
    calc 4 * (J ^ 3 + S.field105 * (S.field9 : ℝ) ^ 2) * J ^ 2
        ≤ 4 * (J ^ 3 + J ^ 2) * J ^ 2 := by gcongr
      _ ≤ 5 * J ^ 5 := by linarith [mul_nonneg (pow_nonneg h6 4) (by linarith : (0 : ℝ) ≤ J - 4)]
  ·
    rw [FinsetPrimesMem.sqrtMulField, hS.η, h15, ← h11]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 8 * (S.field9 : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 9 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by
          gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp; ring
  ·
    intro p hp0 hp
    rw [h16] at hp
    have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
      have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 :=
        calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
          _ ≤ t ^ 4 * t ^ 42 := by
            gcongr
            exact (by norm_num : (32768 : ℝ) ≤ 20 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
          _ = t ^ 46 := by ring
          _ ≤ J := (pow_le_pow_right₀ h8 (by norm_num)).trans h9
          _ = (w ^ 8) ^ 3 := by rw [← h11]; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have h18 : (32 : ℝ) ≤ w ^ 8 := by linarith [one_le_pow₀ (n := 14) h8]
    set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
    have h19 : 0 < q := by positivity
    have h20 : q ≤ 2⁻¹ :=
      calc q ≤ 2 * (4 : ℝ)⁻¹ := by rw [hq]; gcongr; linarith
        _ = 2⁻¹ := by norm_num
    have h22 : q⁻¹ ≤ J := by
      rw [hq, mul_inv, inv_inv, ← h11]
      linarith [pow_le_pow_right₀ hw1 (show 8 ≤ 24 by norm_num)]
    have hH : Real.binEntropy p ≤ q * (t + 1) :=
      calc Real.binEntropy p ≤ Real.binEntropy q :=
            Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans h20⟩ ⟨h19.le, h20⟩ hp
        _ ≤ q * (Real.log q⁻¹ + 1) := binEntropy_le_mul_log (by linarith)
        _ ≤ q * (t + 1) := by
            gcongr; exact (Real.log_le_log (by positivity) h22).trans hL.log_le
    have hsum : Real.binEntropy p + p * (n * S.field93) ≤ (1 / (4 * t ^ 6)) ^ 2 := by
      rw [hS.field93]
      have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) := by gcongr
      have h24 : t + 1 + n * (11 * t) ≤ t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hL.leAndMul.2.1 (by linarith : (0 : ℝ) ≤ t)]
      have hqt : q * t ^ 2 ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [hq, show (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) by ring,
          le_div_iff₀ (by positivity)]
        calc 2 * (w ^ 8)⁻¹ * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 / w ^ 8 := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hwt
      linarith [mul_le_mul_of_nonneg_left h24 h19.le]
    rw [FinsetPrimesMem.mulLamMul]
    calc 4 * (S.lam : ℝ) * √(Real.binEntropy p + p * (n * S.field93))
        ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by
          gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
      _ = S.lam / t ^ 6 := by field_simp

end ExplicitBounds2
