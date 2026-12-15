import Arithmetic.CoreLib.ModP.AlmostAll
import Arithmetic.CoreLib.ModP.StepSubEq
import Arithmetic.CoreLib.ModP.OppositeOfRVCoordsOnLeSub
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs
import Arithmetic.CoreLib.IntegralPowMulGaussianReal
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.StepSubImpStepSubSmul

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
variable [Arithmetic2.NSDef.Def2]
open MetricCone
section Exact
variable {L : Type*} [ValLattice L]
private theorem mul_pow_div_pow_le_exp_sub {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem _root_.Arithmetic2.NSDef.dist_aux_le_lamInv_of_abs_valLattice (c : ℕ)
    (h6 : 4 * c + 1 ≤ Arithmetic2.NSDef.Def2.be) : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ {L : Type} [ValLattice L] (x : RFiltration L) (a : ℝ≥0), Pred42 x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √(Arithmetic2.NSDef.fn284 s) * nrm x ≤ a → dist x (x.aux11 a) ≤ s.lamInvPow c := by
  filter_upwards [Arithmetic2.NSDef.log_le5,
    Arithmetic2.NSDef.aux494,
    Arithmetic2.NSDef.mul_lam_pow_le 1 (4 * c) (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and] with s x2 ⟨ht, hl, tendstoAtTop⟩ x3 ⟨_, _, lamInvPow, _⟩ L _ x a hx ha hσ
  clear h6
  have h8 : 0 < s.lam := by linarith
  have h9 : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √(Arithmetic2.NSDef.fn284 s) := by positivity
    have zero : x = 0 := nrm_eq_zero_iff.1 (le_antisymm              (nonpos_of_mul_nonpos_right hσ root) (zero_le_nrm x))
    have range : StepSubEq x (0 : ℝ≥0) := zero ▸ ⟨RFiltration.const_rFiltration_step_eq_top (by simp), fun _ => RFiltration.const_rFiltration_step_eq⟩
    rw [range.aux_eq4, dist_self]
    exact (lamInvPow c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (lamInvPow c).le two_ne_zero).1 ?_
  calc dist x (x.aux11 a) ^ 2 ≤ a ^ 2 * (2 * ⌈(Arithmetic2.NSDef.fn284 s)⌉₊ * nrm x ^ 2 / a ^ 2) ^ ⌈(Arithmetic2.NSDef.fn284 s)⌉₊ :=
        hx.dist_aux le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-(Arithmetic2.NSDef.fn284 s)) := by
        gcongr
        exact mul_pow_div_pow_le_exp_sub ht pos (zero_le_nrm x) hσ
    _ ≤ (s.lam ^ c) ^ 2 * s.J⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [Real.exp_neg]; exact inv_anti₀ h9 ((Real.log_le_iff_le_exp h9).1 x2)) (sq_nonneg _)
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using x3
    _ = s.lamInvPow c ^ 2 := by rw [Sc.lamInvPow, inv_pow]; field
end Exact
end CoreLib.ModP
