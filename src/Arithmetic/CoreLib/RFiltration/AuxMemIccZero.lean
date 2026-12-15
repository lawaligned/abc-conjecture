module

public import Arithmetic.CoreLib.RFiltration.IntegrableEqGtSub
public import Arithmetic.CoreLib.RFiltration.IntegralIoiPushforwardEqIntegralIoi

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
open MetricCone ModularVal
variable {L : Type*} [ValLattice L] {χ ψ : L → ℝ} {x y : RFiltration L}

def sub4 (χ : L → ℝ) (x : RFiltration L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem integralIoi_eq_integral_sub (int : Integrable (sub4 χ x)) : integralIoiZeroStepAdd χ x = ∫ a, sub4 χ x a :=
  integralIoi_eq_integral_step_sub_le_zero int

theorem integralIoi_zero_rFiltration_eq (h₀ : χ ⊥ = 0) : integralIoiZeroStepAdd χ (0 : RFiltration L) = 0 := by rw [← indic_bot_eq_zero, integralIoi_indic_eq h₀, h₀]

theorem integralIoi_eq_gt_mul (c : ℝ) (χ : L → ℝ) (x : RFiltration L) : integralIoiZeroStepAdd (fun S => c * χ S) x = c * integralIoiZeroStepAdd χ x := by
  simp only [integralIoiZeroStepAdd, ← mul_sub, integral_const_mul, mul_add]

private theorem integral_div_eq_mul_integral {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (predPred : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  classical
  rw [← integral_indicator hs, ← integral_indicator hs, ← smul_eq_mul, ← abs_of_pos ht,
    ← Measure.integral_comp_div, abs_of_pos ht]
  exact integral_congr_ae (.of_forall fun a => by simp only [indicator_apply, predPred])

theorem integralIoi_smul_eq_mul (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : RFiltration L) : integralIoiZeroStepAdd χ (t • x) = t * integralIoiZeroStepAdd χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_ge_zero_smul, integralIoi_zero_rFiltration_eq h₀, NNReal.coe_zero, zero_mul]
  have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  simp only [integralIoiZeroStepAdd, smul_step_step ht, mul_add]
  rw [integral_div_eq_mul_integral measurableSet_Ioi pos (fun a => by simp [div_pos_iff_of_pos_right pos])
      fun a => χ (x.step a),
    integral_div_eq_mul_integral measurableSet_Iic pos (fun a => by simp [div_le_iff₀ pos]) fun a => χ (x.step a) - χ ⊤]

theorem integral_smul_step_eq {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : RFiltration L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [zero_rFiltration_step_zero, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := by simpa
  have := lintegral_map_equiv (μ := volume) (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
  rw [MeasurableEquiv.coe_mulRight₀, Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv,
    abs_of_nonneg t.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul] at this
  simp only [smul_step_step ht, div_eq_mul_inv, this]

theorem integralIoi_sub_integralIoi_le {C : ℝ} (hC : 0 ≤ C) (subLe : ∀ S T, χ S - χ T ≤ C * spread S T)
    (hx : Integrable (sub4 χ x)) (hy : Integrable (sub4 χ y)) :
    integralIoiZeroStepAdd χ x - integralIoiZeroStepAdd χ y ≤ C * √(totalOf L) * dist x y := by
  rw [integralIoi_eq_integral_sub hx, integralIoi_eq_integral_sub hy, ← integral_sub hx hy, mul_assoc]
  refine (integral_mono (hx.sub hy) ((spread_step_integral x y).1.const_mul C) fun a => ?_).trans ?_
  · simpa only [Pi.sub_apply, sub4, sub_sub_sub_cancel_right] using subLe _ _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (spread_step_integral x y).2 hC

theorem _root_.CoreLib.ModularVal.sub_le_mul_spread {C : ℝ} (inner_Inner_ : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T))
    (S T : L) : χ S - χ T ≤ C * spread S T := by
  have h₁ := (abs_le.1 (inner_Inner_ S (S ⊓ T) inf_le_left)).2
  have h₂ := (abs_le.1 (inner_Inner_ T (S ⊓ T) inf_le_right)).1
  rw [spread_eq_add_sub]
  linarith

theorem integrable_sub {lo hi : ℝ → ℝ} (field91 : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (sub4 χ x) :=
  integrable_of_le_of_le (field91.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => sub_le_sub_right (le a).1 _)
    (.of_forall fun a => sub_le_sub_right (le a).2 _) hlo hhi

theorem aux_mem_icc_zero (A : ℝ≥0) (x : RFiltration L) : x.aux11 A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [aux_step_eq_le, step_eq2, zero_rFiltration_step_zero]
    split_ifs <;> first | exact le_top | exact inf_le_left | exact inf_le_right | linarith [A.coe_nonneg]
  · rw [aux_step_eq_le, step_eq_step6, zero_rFiltration_step_zero]
    split_ifs <;> first | exact bot_le | exact le_sup_left | exact le_sup_right | linarith [A.coe_nonneg]

end RFiltration
end CoreLib
