import Arithmetic.CoreLib.ModP.FactorsThruAddMul
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.IsRatAddAddAbs
import Arithmetic.CoreLib.ModP.PermuteOmitNeZero

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSIsValid
variable [Arithmetic2.NSDef.Def2]
open MetricCone NSLam
theorem _root_.Arithmetic2.NSDef.struct_one_pow (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (p : PrimeWindow C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    Struct23 s ((p.1 : ℕ) ^ n) (s.fn65 n C₀ k') (s.fn65 n C₀ k) := by
  filter_upwards [Arithmetic2.NSDef.pred_toInt_of_abs_neZero n (C₀ := C₀) (by omega),
    Arithmetic2.NSDef.le_logDef_and_logDef_le_add_mul n (C₀ := C₀) (by omega),
    Arithmetic2.NSDef.le269 18 (Arithmetic2.NSDef.le204 (by norm_num))] with
    s fn218 ⟨_, _, base⟩ tendstoAtTop p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.eqEq16 n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.eqEq16 n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have pow_le10 : ∀ i, 1 ≤ i → s.eqEq16 n C₀ ≤ s.fn65 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.le187 _ _ _, s.le187 _ _ _, fun X hX => (fn218 _ X (pow_le10 k' (by omega)) hX).2 p,
    fun Y hY => (fn218 _ Y (pow_le10 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.fn65 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.fn65, Sc.fn65]
    push_cast
    have pow : (1 : ℝ) ≤ s.eqEq16 n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.eqEq16 n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.eqEq16 n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.eqEq16 n C₀ : ℝ) ^ k * s.eqEq16 n C₀ := by gcongr
      _ ≤ (s.eqEq16 n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end CoreLib.ModP.NSIsValid
