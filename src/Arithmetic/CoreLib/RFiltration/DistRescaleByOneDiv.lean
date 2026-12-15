module

public import Arithmetic.CoreLib.RFiltration.DenseRFiltrationAbsRange
public import Arithmetic.CoreLib.Convexity.GeodPtEqGeodPt

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration.NSAuxAverageEq
variable {L : Type*} [ValLattice L]

theorem integrable_eq_gt_mul2 (x y : RFiltration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (joint x y) :=
  (memLp_eq_gt_one x y).integrable_mul (memLp_eq_gt_joint x y)

theorem integralOne_eq_integral_pow_lawOn (x : RFiltration L) : integralOneMulJointTheorem x x = ∫ a, a ^ 2 ∂x.lawOn := by
  rw [integralOneMulJointTheorem, joint_eq_map_eq_gt, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem integralOne_eq_integral_one (x y : RFiltration L) : integralOneMulJointTheorem x x = ∫ p, p.1 ^ 2 ∂joint x y := by
  rw [integralOne_eq_integral_pow_lawOn, ← joint_map_eq_lawOn2 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integralOne_eq_integral_pow (x y : RFiltration L) : integralOneMulJointTheorem y y = ∫ p, p.2 ^ 2 ∂joint x y := by
  rw [integralOne_eq_integral_pow_lawOn, ← joint_map_eq_lawOn x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integral_mul_one_pow (x y : RFiltration L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂joint x y = α * integralOneMulJointTheorem x x + β * integralOneMulJointTheorem y y + γ * integralOneMulJointTheorem x y := by
  have h₁ := (memLp_eq_gt_one x y).integrable_sq.const_mul α
  have h₂ := (memLp_eq_gt_joint x y).integrable_sq.const_mul β
  have h₃ : Integrable (fun p : ℝ × ℝ => α * p.1 ^ 2 + β * p.2 ^ 2) (joint x y) := h₁.add h₂
  rw [integral_add h₃ ((integrable_eq_gt_mul2 x y).const_mul γ), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, ← integralOne_eq_integral_one, ← integralOne_eq_integral_pow, ← integralOneMulJointTheorem]

theorem dist_pow_eq_integralOne (x y : RFiltration L) : dist x y ^ 2 = integralOneMulJointTheorem x x + integralOneMulJointTheorem y y - 2 * integralOneMulJointTheorem x y := by
  calc dist x y ^ 2 = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + -2 * (p.1 * p.2)) ∂joint x y := by
        rw [dist_pow_eq_integral_pow]; congr 1; ext p; ring
    _ = integralOneMulJointTheorem x x + integralOneMulJointTheorem y y - 2 * integralOneMulJointTheorem x y := by rw [integral_mul_one_pow]; ring

theorem integralOne_rescaleBy_eq_mul (s t : ℝ≥0) (x y : RFiltration L) : integralOneMulJointTheorem (rescaleBy s x) (rescaleBy t y) = s * t * integralOneMulJointTheorem x y := by
  rw [integralOneMulJointTheorem, joint_rescaleBy_eq_joint_map_eq_gt, integral_map (by fun_prop) (by fun_prop), integralOneMulJointTheorem, ← integral_const_mul]
  congr 1; ext p; ring

theorem rescaleBy_one_eq (x : RFiltration L) : rescaleBy 1 x = x := by ext a; simp [rescaleBy_step_eq_zero]

theorem rescaleBy_zero_eq_const_zero (x : RFiltration L) : rescaleBy 0 x = const 0 := by ext a; simp [rescaleBy_step_eq_zero]

theorem integralOne_rescaleBy_eq_mul_integralOne (t : ℝ≥0) (x y : RFiltration L) : integralOneMulJointTheorem x (rescaleBy t y) = t * integralOneMulJointTheorem x y := by
  simpa [rescaleBy_one_eq] using integralOne_rescaleBy_eq_mul 1 t x y

theorem integralOne_const_zero_eq (x : RFiltration L) : integralOneMulJointTheorem x (const 0) = 0 := by
  simpa [rescaleBy_zero_eq_const_zero] using integralOne_rescaleBy_eq_mul_integralOne 0 x x

theorem dist_const_zero_pow (x : RFiltration L) : dist x (const 0) ^ 2 = integralOneMulJointTheorem x x := by
  rw [dist_pow_eq_integralOne, integralOne_const_zero_eq, integralOne_const_zero_eq]; ring

theorem integralOne_aux_eq_integralOne_add_integralOne (x y : RFiltration L) : integralOneMulJointTheorem (aux16 x y) (aux16 x y) = integralOneMulJointTheorem x x + integralOneMulJointTheorem y y + 2 * integralOneMulJointTheorem x y := by
  calc integralOneMulJointTheorem (aux16 x y) (aux16 x y) = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + 2 * (p.1 * p.2)) ∂joint x y := by
        rw [integralOne_eq_integral_pow_lawOn, aux_lawOn_eq_joint_map_eq_gt, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = integralOneMulJointTheorem x x + integralOneMulJointTheorem y y + 2 * integralOneMulJointTheorem x y := by rw [integral_mul_one_pow]; ring

theorem integralOne_aux_eq_integralOne (x y : RFiltration L) : integralOneMulJointTheorem x (aux16 x y) = integralOneMulJointTheorem x x + integralOneMulJointTheorem x y := by
  calc integralOneMulJointTheorem x (aux16 x y) = ∫ p, (1 * p.1 ^ 2 + 0 * p.2 ^ 2 + 1 * (p.1 * p.2)) ∂joint x y := by
        rw [integralOneMulJointTheorem, joint_aux_eq_joint_eq_gt, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = integralOneMulJointTheorem x x + integralOneMulJointTheorem x y := by rw [integral_mul_one_pow]; ring

theorem convexity2 : Convexity (RFiltration L) := by
  have := completeSpace2 (L := L)
  refine Convexity.convexity3 dense_rFiltration_abs_range2 fun x hx y hy => ⟨rescaleBy (1 / 2) (aux16 x y), fun z _ => ?_⟩
  have x2 := integralOne_add_integralOne_le z hx hy
  rw [dist_pow_eq_integralOne, dist_pow_eq_integralOne, dist_pow_eq_integralOne, dist_pow_eq_integralOne, integralOne_rescaleBy_eq_mul, integralOne_rescaleBy_eq_mul_integralOne, integralOne_aux_eq_integralOne_add_integralOne]
  push_cast
  linarith

theorem mul_rescaleBy_eq_rescaleBy_mul_rescaleBy (s t : ℝ≥0) (x : RFiltration L) : rescaleBy (s * t) x = rescaleBy s (rescaleBy t x) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, rescaleBy_zero_eq_const_zero, rescaleBy_zero_eq_const_zero]
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · have pos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
    rw [mul_zero, rescaleBy_zero_eq_const_zero, rescaleBy_step_eq_step hs, const_rFiltration_step_eq_le_top_bot, const_rFiltration_step_eq_le_top_bot]
    simp only [div_le_iff₀ pos, zero_mul]
  · rw [rescaleBy_step_eq_step (mul_ne_zero hs ht), rescaleBy_step_eq_step hs, rescaleBy_step_eq_step ht, NNReal.coe_mul, div_div]

theorem dist_rescaleBy_eq_mul_dist (t : ℝ≥0) (x y : RFiltration L) : dist (rescaleBy t x) (rescaleBy t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_pow_eq_integralOne, dist_pow_eq_integralOne, integralOne_rescaleBy_eq_mul, integralOne_rescaleBy_eq_mul, integralOne_rescaleBy_eq_mul]
  ring

theorem dist_rescaleBy_eq_abs_sub_abs_mul (s t : ℝ≥0) (x : RFiltration L) :
    dist (rescaleBy s x) (rescaleBy t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, dist_const_zero_pow, dist_pow_eq_integralOne, integralOne_rescaleBy_eq_mul,
    integralOne_rescaleBy_eq_mul, integralOne_rescaleBy_eq_mul]
  ring

theorem dist_rescaleBy_one_div (x y : RFiltration L) : dist x (rescaleBy (1 / 2) (aux16 x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_pow_eq_integralOne, dist_pow_eq_integralOne, integralOne_rescaleBy_eq_mul, integralOne_rescaleBy_eq_mul_integralOne,
    integralOne_aux_eq_integralOne_add_integralOne, integralOne_aux_eq_integralOne]
  push_cast
  ring

end RFiltration.NSAuxAverageEq
end CoreLib
