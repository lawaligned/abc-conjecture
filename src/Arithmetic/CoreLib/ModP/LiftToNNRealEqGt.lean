module

public import Arithmetic.CoreLib.ModP.BigSumAddOneEqGt
import Arithmetic.CoreLib.ModP.IntegralEqGtToNNReal

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j} [W.IsDense]

theorem FinSystemVecNe.lift_toNNReal_eq_gt (O : FinSystemVecNe D η l G) (h : Struct39 p η l) (hG : And3 D η l j G) {q : OmegaImpZMod W (j + 1)}
    (hq : O.Lift (upperEndToNNRealDef η l) (fn235 η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • fn235 η l) (aux28 W l.toNNReal fun E => ρ • q E) := by
  have hl : 0 < l := by linarith [h.field51]
  have le : l ≤ upperEnd η l := by rw [upperEnd]; nlinarith [h.zeroLt6]
  refine NSFintypeDecidableEq.lift_eq_gt_aux h hG (hq.smul h hG ρ) (Real.toNNReal_pos.2 hl).ne'
    ((Real.toNNReal_le_toNNReal le).trans (le_mul_of_one_le_left' hρ)) (fun μ => mul_le_mul_right ?_ ρ) fun μ hμ => ?_
  · exact (Real.le_toNNReal_iff_coe_le (hl.le.trans le)).2 (by nlinarith [(h.le201 μ).1, h.ltOneDiv])
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.le201 μ).2.1 e)), smul_eq_mul, mul_zero]
theorem FinSystemVecNe.dist_aux_toNNReal_eq (O : FinSystemVecNe D η l G) (h : Struct39 p η l) (hG : And3 D η l j G) {q : OmegaImpZMod W (j + 1)}
    (hq : O.Lift (upperEndToNNRealDef η l) (fn235 η l) q) : ∃ G', O.Lift 1 (windowInd η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, IsUniform L →
      dist (aux28 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : l.toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by linarith [h.field51])).ne'
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  obtain ⟨q', hq'⟩ := FinSystemVecNe.lift2 h hG (fun n => O.lift_toNNReal_eq_gt h hG hq (one_le n)) ((admissibleWt_windowInd η l).smul l.toNNReal)
    (squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => NSFintypeDecidableEq.integral_eq_gt_toNNReal h (one_le n))
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l ^ 2)))
  have lift := hq'.smul h hG l.toNNReal⁻¹
  rw [inv_mul_cancel₀ hl, inv_smul_smul₀ hl] at lift
  refine ⟨_, lift, fun ρ hρ L hL => ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hl, one_smul, NSFintypeDecidableEq.dist_pow_eq_integral h hG (O.lift_toNNReal_eq_gt h hG hq hρ) hq' hL]
  exact NSFintypeDecidableEq.integral_eq_gt_toNNReal h hρ
theorem FinSystemVecNe.Lift.add_one {O : FinSystemVecNe D η l G} (h : Struct39 p η l) (hG : And3 D η l j G) {G' : OmegaImpZMod W (j + 1)}
    (hG' : O.Lift 1 (windowInd η l) G') : And3 D η l (j + 1) G' := by
  refine ⟨hG'.eqvIsEqvIsEqvIs, fun β E hE => hG'.twistBy h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl, fun E hE => ?_,
    fun E hE => ?_, hG.add_ofRVP h hG'.eqvIsEqvIsEqvIs (by simpa using hG'.le)
      ((O.lift_one_zero_add h hG).mono h hG hG' le_rfl fun _ _ => zero_le)
      (hG'.mono h hG (O.lift_one_ofRVP h hG) le_rfl fun μ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) μ)⟩
  · convert hG'.imp2 E hE using 1
    refine NSFintypeDecidableEq.bigSum_eq_bigSum4 fun i hi => congrArg (D.field118 · _) (funext fun μ => ?_)
    rw [NSFintypeDecidableEq.ltSmul_eq_lt_mul (γ := windowInd η l) fun μ hμ => Set.indicator_of_notMem hμ _, one_mul]
    split_ifs with h₁ h₂
    exacts [rfl, rfl, absurd (Finset.mem_range.1 hi) (by omega)]
  · rw [hG'.totalOf h hG hE, h.integral_windowInd_eq_logRatio_integral.1]
    push_cast
    ring

end CoreLib.ModP
