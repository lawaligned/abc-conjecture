import Arithmetic.CoreLib.ModP.ToInt
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.PredOfAbsOmega
import Arithmetic.CoreLib.ModP.IsUniformCoordOf2
import Mathlib.Algebra.Order.Star.Real

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.PosPath
variable [Arithmetic2.NSDef.Def2]
open MetricCone
structure _root_.Arithmetic2.NSDef.LeLamMulPowLe (s : Sc) : Prop where
  t : 100 ≤ (Arithmetic2.NSDef.fn284 s)
  lam : 100 * (Arithmetic2.NSDef.fn284 s) ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem _root_.Arithmetic2.NSDef.leLam2 : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, Arithmetic2.NSDef.LeLamMulPowLe s := by
  filter_upwards [Arithmetic2.NSDef.le254 100 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.mul_pow_le_lam 100 2 (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.aux494] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace LeLamMulPowLe
variable {s : Sc} (h : Arithmetic2.NSDef.LeLamMulPowLe s)
include h
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.zero_lt : 0 < (Arithmetic2.NSDef.fn284 s) := by linarith [h.t]
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.mul_le_pow2 : 100 * (Arithmetic2.NSDef.fn284 s) ≤ (Arithmetic2.NSDef.fn284 s) ^ 2 := by nlinarith [h.t]
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.le24 : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.mul_le_pow2]
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.one_le15 : 1 ≤ s.lam := by linarith [h.le24]
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.zero_lt_lam : 0 < s.lam := by linarith [h.le24]
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.zero_lt_invPow (a : ℕ) : 0 < (Arithmetic2.NSDef.invPowDefDef s) a := pow_pos (inv_pos.2 h.zero_lt) a
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.zero_lt_lamInv (c : ℕ) : 0 < s.lamInvPow c := pow_pos (inv_pos.2 h.zero_lt_lam) c
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.invPow_le_invPow {a b : ℕ} (hab : a ≤ b) : (Arithmetic2.NSDef.invPowDefDef s) b ≤ (Arithmetic2.NSDef.invPowDefDef s) a :=
  pow_le_pow_of_le_one (inv_pos.2 h.zero_lt).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.lamInv_le_lamInv {a b : ℕ} (hab : a ≤ b) : s.lamInvPow b ≤ s.lamInvPow a :=
  pow_le_pow_of_le_one (inv_pos.2 h.zero_lt_lam).le (inv_le_one_of_one_le₀ h.one_le15) hab
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.lamInv_le_one (c : ℕ) : s.lamInvPow c ≤ 1 := h.lamInv_le_lamInv (Nat.zero_le c)
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.lam_mul_lamInv_one_eq_one : s.lam * s.lamInvPow 1 = 1 := by rw [Sc.lamInvPow, pow_one, mul_inv_cancel₀ h.zero_lt_lam.ne']
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.pow_mul_invPow_add_eq_invPow (r a : ℕ) : (Arithmetic2.NSDef.fn284 s) ^ r * (Arithmetic2.NSDef.invPowDefDef s) (a + r) = (Arithmetic2.NSDef.invPowDefDef s) a := by
  rw [Arithmetic2.NSDef.invPowDefDef, Arithmetic2.NSDef.invPowDefDef, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.zero_lt.ne', one_pow, mul_one]
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.mul_invPow_add_one_le_invPow (a : ℕ) : 100 * (Arithmetic2.NSDef.invPowDefDef s) (a + 1) ≤ (Arithmetic2.NSDef.invPowDefDef s) a := by
  rw [← h.pow_mul_invPow_add_eq_invPow 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.zero_lt_invPow _).le
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.mul_invPow_le_invPow {a b : ℕ} (hab : a < b) : 100 * (Arithmetic2.NSDef.invPowDefDef s) b ≤ (Arithmetic2.NSDef.invPowDefDef s) a :=
  le_trans (mul_le_mul_of_nonneg_left (h.invPow_le_invPow hab) (by norm_num)) (h.mul_invPow_add_one_le_invPow a)
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.mul_invPow_le_one {a : ℕ} (ha : 0 < a) : 100 * (Arithmetic2.NSDef.invPowDefDef s) a ≤ 1 := h.mul_invPow_le_invPow ha
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.pow_le_pow4 {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.one_le15 hab
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.mul_lam_pow_le_lam_pow {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.le24 (pow_pos h.zero_lt_lam a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.pow_le_pow4 hab
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.one_le_pow_one2 (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.one_le15
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.pow_add_pow_le3 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.mul_lam_pow_le_lam_pow ha, h.mul_lam_pow_le_lam_pow hb, h.one_le_pow_one2 m]
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.mul_lam_mul_pow_le_lam_pow : 100 * (s.lam * (Arithmetic2.NSDef.fn284 s) ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.zero_lt_lam]
theorem _root_.Arithmetic2.NSDef.LeLamMulPowLe.le_pow19 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.one_le15.trans h.J) three_ne_zero
end LeLamMulPowLe
theorem _root_.Arithmetic2.NSDef.one_le_eqEq2 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, 1 ≤ s.eqEq16 n C₀ := by
  filter_upwards [Arithmetic2.NSDef.le_logDef_and_logDef_le_add_mul n h,
    Arithmetic2.NSDef.le254 1 (Arithmetic2.NSDef.le204 (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logDefFilter, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end CoreLib.ModP.PosPath
