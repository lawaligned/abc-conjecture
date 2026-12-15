import Arithmetic.CoreLib.ModP.DependsOnRVSmul
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.Lemmas
import Arithmetic.CoreLib.ModP.LamLeUpperEndInvPow

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLam
variable [Arithmetic2.NSDef.Def2]
open MetricCone
structure _root_.Arithmetic2.NSDef.Lam (s : Sc) (n C₀ p : ℕ) : Prop where
  le9 : 10 ≤ s.J
  le6 : 2 ≤ (Arithmetic2.NSDef.fn284 s)
  le19 : (n : ℝ) + 1 ≤ (Arithmetic2.NSDef.fn284 s)
  leLam : (Arithmetic2.NSDef.fn284 s) ≤ s.lam
  sq_le : (Arithmetic2.NSDef.fn284 s) ^ 2 ≤ s.J
  mulLamPowMulPow : 16 * s.lam ^ 2 * pow2 s ≤ 1
  leMulAddLogLe : ∀ k ≤ 2 * n + 51, Real.log (s.fn65 n C₀ k) ≤ s.J
  logPowLePow : Real.log (p ^ n : ℕ) ≤ (Arithmetic2.NSDef.fn284 s) ^ 2
  ratio : ∀ k, 2 * (s.fn65 n C₀ k : ℝ) * s.J ^ 5 ≤ s.fn65 n C₀ (k + 1)
  mulPowAddOneMul2 : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.fn65 n C₀ (k + 1)
  oneLe3 : 1 ≤ p
theorem _root_.Arithmetic2.NSDef.lam_pow_mul_pow_le_lamInv (c : ℕ)
    (h6 : 4 * c + 1 ≤ Arithmetic2.NSDef.Def2.be) : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, s.lam ^ c * pow2 s ≤ s.lamInvPow c := by
  filter_upwards [Arithmetic2.NSDef.lam_pow_mul_sqrt_of_abs_zero c (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le269 0 (Arithmetic2.NSDef.le204 (by norm_num))] with s h h0
  clear h6
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.Arithmetic2.NSDef.lam_one (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] [Arithmetic2.NSDef.Pred12 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ p : PrimeWindow C₀ s.J, Arithmetic2.NSDef.Lam s n C₀ p.1 := by
  filter_upwards [Arithmetic2.NSDef.le269 10 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.aux494,
    Arithmetic2.NSDef.le254 (n + 1) (Arithmetic2.NSDef.add_one_le n),
    Arithmetic2.NSDef.mul_pow_le_lam 1 2 (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.lam_pow_mul_pow_le_lamInv 3 (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le_lam 16 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le_logDef_and_logDef_le_add_mul n (by omega : 1 ≤ C₀),
    Arithmetic2.NSDef.mul_pow_le_lam ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (Arithmetic2.NSDef.mul_add_mul_add_mul_add_le n C₀) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le254 ((n + 4) * C₀ + 21) (Arithmetic2.NSDef.add_mul_add_le n C₀)]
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
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * (Arithmetic2.NSDef.fn284 s)) := by
          gcongr
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logDefFilter n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (Arithmetic2.NSDef.fn284 s) ^ 2 := by nlinarith
  · rw [h8, h8, pow_succ b]
    nlinarith [h9 k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (h9 k))]
  · rw [h8, pow_succ b]
    nlinarith [h9 k]
namespace Lam
variable {s : Sc} {n C₀ p : ℕ} (h : Arithmetic2.NSDef.Lam s n C₀ p)
include h
theorem _root_.Arithmetic2.NSDef.Lam.le232 : 2 ≤ s.J := by linarith [h.le9]
theorem _root_.Arithmetic2.NSDef.Lam.log_card_zMod_pow_le [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.logPowLePow.trans h.sq_le
theorem _root_.Arithmetic2.NSDef.Lam.fn71 (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have tendstoAtTop : 0 < s.J := by linarith [h.le9]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one tendstoAtTop]; exact h.le9)
end Lam
end CoreLib.ModP.NSLam
