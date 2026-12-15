module

public import Arithmetic.CoreLib.ModP.DependsOnRVSmul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLam
open MetricCone

structure Lam (s : Sc) (n C₀ p : ℕ) : Prop where
  le9 : 10 ≤ s.J
  le6 : 2 ≤ s.t
  le19 : (n : ℝ) + 1 ≤ s.t
  leLam : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  mulLamPowMulPow : 16 * s.lam ^ 2 * pow2 s ≤ 1
  leMulAddLogLe : ∀ k ≤ 2 * n + 51, Real.log (s.fn65 n C₀ k) ≤ s.J
  logPowLePow : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.fn65 n C₀ k : ℝ) * s.J ^ 5 ≤ s.fn65 n C₀ (k + 1)
  mulPowAddOneMul2 : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.fn65 n C₀ (k + 1)
  oneLe3 : 1 ≤ p

theorem lam_pow_mul_pow_le_lamInv (c : ℕ) : ∀ᶠ s : Sc in abs5, s.lam ^ c * pow2 s ≤ s.lamInvPow c := by
  filter_upwards [lam_pow_mul_sqrt_of_abs_zero c, le269 0] with s h h0
  exact h _ _ (by positivity) le_rfl le_rfl

theorem lam_one (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in abs5, ∀ p : PrimeWindow C₀ s.J, Lam s n C₀ p.1 := by
  filter_upwards [le269 10, aux494, le254 (n + 1), mul_pow_le_lam 1 2, lam_pow_mul_pow_le_lamInv 3, le_lam 16, le_logDef_and_logDef_le_add_mul n (by omega : 1 ≤ C₀),
    mul_pow_le_lam ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1, le254 ((n + 4) * C₀ + 21)]
    with s tendstoAtTop ⟨ht, x2, x3⟩ hn hsq hκ x4 ⟨_, x5, hbase⟩ x6 hc p
  set b : ℝ := (s.eqEq16 n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have h6 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    h6.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have h8 : ∀ k, (s.fn65 n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.fn65, hb]
  have h9 : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨tendstoAtTop, ht, hn, x2, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.lamInvPow 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * pow2 s ≤ s.lam * s.lam ^ 2 * pow2 s := by gcongr; exact zero_le_pow2 s
      _ = s.lam ^ 3 * pow2 s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.fn65 n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [h8]; positivity) (by rw [h8, pow_succ]; nlinarith [h9 k])
      _ = (k + 1) * s.logDefFilter n C₀ := by rw [Real.log_pow, Sc.logDefFilter]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logDefFilter n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [h8, h8, pow_succ b]
    nlinarith [h9 k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (h9 k))]
  · rw [h8, pow_succ b]
    nlinarith [h9 k]

namespace Lam
variable {s : Sc} {n C₀ p : ℕ} (h : Lam s n C₀ p)
include h
theorem le232 : 2 ≤ s.J := by linarith [h.le9]
theorem zero_lt_lam : 0 < s.lam := by linarith [h.le6, h.leLam]
theorem eq_lam : (s.eq24 : ℝ) = s.lam := Real.coe_toNNReal _ h.zero_lt_lam.le
theorem zero_invPow_and_invPow_one : 0 ≤ s.invPow ∧ s.invPow ≤ 1 := by
  have ht : 2 ≤ Real.log s.J := h.le6
  exact ⟨by unfold Sc.invPow; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
theorem lam_le_upperEnd_invPow : s.lam ≤ upperEndToNNRealDefToNNGe s.invPow s.lam ∧ (upperEndToNNRealDefToNNGe s.invPow s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.zero_invPow_and_invPow_one
  have := h.zero_lt_lam
  rw [upperEndToNNRealDefToNNGe, Real.coe_toNNReal _ (by unfold upperEnd; positivity), upperEnd]
  constructor <;> nlinarith
theorem logRatio_le : logRatio s.invPow ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.zero_invPow_and_invPow_one
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
theorem one_le17 (r : ℕ) : 1 ≤ s.fn258 r ∧ (s.fn258 r : ℝ) = s.t ^ r := by
  have : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.le6])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
theorem mul_pow_le_one {ϱ : ℝ} (h6 : ϱ ≤ 2 * s.lam) : 4 * ϱ * pow2 s ≤ 1 := by
  have := zero_le_pow2 s
  have h1 : 1 ≤ s.lam := by linarith [h.le6, h.leLam]
  have : ϱ * pow2 s ≤ 2 * s.lam ^ 2 * pow2 s := by gcongr; nlinarith
  nlinarith [h.mulLamPowMulPow, mul_nonneg (sq_nonneg s.lam) (zero_le_pow2 s)]
theorem log_card_zMod_pow_le [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.logPowLePow.trans h.sq_le
theorem log_card_zMod_le {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.fn65 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.leMulAddLogLe k hk
theorem div_le {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.le9]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
theorem fn71 (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have tendstoAtTop : 0 < s.J := by linarith [h.le9]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one tendstoAtTop]; exact h.le9)
theorem pow_le_pow_add_one : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.oneLe3) (by omega)
theorem mul_pow_add_one_le_add_one (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.fn65 n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.le9]))).trans (h.mulPowAddOneMul2 k)
theorem pow_div_add_one (k : ℕ) : (p : ℝ) ^ n / s.fn65 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.div_le (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.mulPowAddOneMul2 k))
  have := h.pow_le_pow_add_one
  have : 0 < s.J := by linarith [h.le9]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end Lam

end CoreLib.ModP.NSLam
