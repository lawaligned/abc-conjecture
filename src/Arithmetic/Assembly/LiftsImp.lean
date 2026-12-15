import Arithmetic.Assembly.Bounds
import Arithmetic.ExplicitBounds.GlobalSystemDegreeFnScaleStruct
import Arithmetic.ExplicitBounds.PowLeImpPowLeTheoremIccPow
import Arithmetic.E.NSEq.GlobalSystem3
import Arithmetic.E.NSEq.GlobalSystem
import Arithmetic.E.NSEq.FintypeDecidable
import Arithmetic.E.NSEq.GlobalSystem2
import Arithmetic.E.NSEq.Lemmas

noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone E E.NSEq14 E.Lifting

theorem logLe_liftExp_mul {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((ExplicitBounds2.maxDefMulPow 2000 n : ℝ) + 1) ^ 3 ≤ t) (tendstoAtTop : t ^ (liftExp n * 530) ≤ J)
    (h6 : Real.log J ≤ t) : ExplicitBounds2.LogLeAnd n (liftExp n) (liftExp n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ ExplicitBounds2.maxDefMulPow 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ ExplicitBounds2.maxDefMulPow 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have h8 : 2000 ≤ ExplicitBounds2.maxDefMulPow 2000 n := le_max_right _ _
  have eqGt23 : (ExplicitBounds2.maxDefMulPow 2000 n : ℝ) + 1 ≤ ((ExplicitBounds2.maxDefMulPow 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((ExplicitBounds2.maxDefMulPow 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have powerOf : ∀ k ≤ liftExp n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans tendstoAtTop
  have h9 : t ≤ J := by simpa using powerOf 1 (by unfold liftExp; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (liftExp n * 530) ≤ J := tendstoAtTop
  have h10 : ((liftExp n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((liftExp n * 530 : ℕ) : ℝ) ≤ (liftExp n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (liftExp n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := h6
  exact ⟨h6, by linarith, by unfold liftExp; omega, ⟨h10, by linarith, by nlinarith⟩, hC,
    powerOf _ (by unfold liftExp; omega)⟩

theorem log_le4 {n K : ℕ} {J t : ℝ} (hn : 0 < n) (hT : 10 ^ 6 * ((ExplicitBounds2.maxDefMulPow 2000 n : ℝ) + 1) ^ 3 ≤ t) (tendstoAtTop : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ ExplicitBounds2.maxDefMulPow 2000 n := Nat.cast_nonneg _
  have eqGt23 : (1 : ℝ) ≤ ((ExplicitBounds2.maxDefMulPow 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have relAlgDef : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans tendstoAtTop)
  have powerOf : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem liftsImp : LiftsImpGlobalSystem := by
  intro hL A d hc n J t 𝔖 hn hT tendstoAtTop x2 h𝔖 card
  have hB := logLe_liftExp_mul hT tendstoAtTop (log_le4 hn hT tendstoAtTop x2)
  have h6 : (20 : ℝ) ≤ t := by linarith [hB.leAndMul.2.1, Nat.cast_nonneg (α := ℝ) n]
  have powerOf : ∀ k ≤ liftExp n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans tendstoAtTop
  have lifts := hL d hc n J t hn hT hB.powLe2 x2
  have small : 3 * NSEq14.invPow t < 1 - 1 / 2 := by
    have : NSEq14.invPow t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h6) 2
    linarith
  obtain ⟨ζ, ζ', leMemField, field38⟩ := addFintype_invPow_field_invPow (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.le16])
    (by linarith) small (powerOf _ (by unfold liftExp; omega)) (by linarith [hB.le12]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := NSEq14.Struct35.powLe5 (ExplicitBounds2.powLe4 ExplicitBounds2.powLe3)
    (NSEq14.Struct35.globalSystem103 NSEq14.Struct35.globalSystem35) (NSEq14.Struct35.fintypeDecidable46 ExplicitBounds2.fintypeDecidable42)
    NSEq14.Struct35.globalSystem99 NSEq14.Struct35.NSGlobalSystem.globalSystem23
    ⟨liftExp n, liftExp n * 530, 2000, J, t, hc, hB, ζ, ζ', leMemField, field38⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end Arithmetic2.Assembly
