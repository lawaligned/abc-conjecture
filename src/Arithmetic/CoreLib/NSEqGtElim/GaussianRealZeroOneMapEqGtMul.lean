module

public import Arithmetic.CoreLib.GaussianRealZeroOneRealAbs
import Arithmetic.CoreLib.NSAverage.TendstoEqGtMulIntegralMaxSub
import Arithmetic.CoreLib.IntegrableOnIoiZero

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace CoreLib.NSEqGtElim
open MetricCone

private theorem integrable_eq_gt_mul2 (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem integral_max_sub_mul (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = integralMaxMul d ϑ := by
  have sym : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [integralMaxMul, ← sym, integral_map (by fun_prop) (by fun_prop), sym]
  simp only [mul_neg, neg_neg]

theorem mul_integral_ioi_zero (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (integralMaxMul d ϑ + integralMaxMul d ϑ) = d ^ 2 := by
  have anti : Antitone (integralMaxMul d) := fun ϑ x2 h =>
    integral_mono (NSAverage.integrable_eq_gt_zero (integrable_eq_gt_mul2 d) _) (NSAverage.integrable_eq_gt_zero (integrable_eq_gt_mul2 d) _)
      fun z => max_le_max_right 0 (sub_le_sub_left h _)
  have int := integrableOn_ioi_zero2 anti (zero_le_integralMax d) fun _ => le_rfl
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have sq := (NSAverage.integral_pow_eq (by fun_prop) (integrable_eq_gt_mul2 d)
    (by simp only [integral_max_sub_mul]; exact int.add int)).2
  simp only [integral_max_sub_mul, mul_pow, integral_const_mul, second, mul_one] at sq
  exact sq.symm

variable {L : Type*} [ValLattice L]

theorem integral_max_one_sub_zero_joint_zero (y : RFiltration L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂(RFiltration.joint y 0) = ∫ a, max (a - ϑ) 0 ∂y.lawOn := by
  have e := RFiltration.joint_rescaleBy_eq_joint_map_eq_gt 1 0 y y
  rw [RFiltration.rescaleBy_one_eq, RFiltration.rescaleBy_zero_eq_const_zero, ← RFiltration.zero_eq_zero15] at e
  rw [e, RFiltration.lawOn, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp

theorem lawOn_eq_gaussianReal_zero {y : RFiltration L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.lawOn = integralMaxMul d ϑ) :
    y.lawOn = (gaussianReal 0 1).map fun z => d * z := by
  refine NSAverage.eq247 ((RFiltration.memLp_lawOn y).integrable one_le_two)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrable_eq_gt_mul2 d)) fun ϑ => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), integralMaxMul]

theorem gaussianReal_zero_one_map_eq_gt_mul (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = gaussianRealZeroOneRealAbs d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem gaussianReal_zero_one_map {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
  exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.preimage (mul_right_injective₀ hd)) _

theorem eq_smul2 {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] {x y : X} {ξ : ℝ≥0}
    (hn : nrm y = ξ * nrm x) (hd : dist y x = |(ξ : ℝ) - 1| * nrm x) : y = ξ • x := by
  have prod := dist_pow_eq_pow_add y x
  have sq := dist_pow_eq_pow_add y (ξ • x)
  rw [hd, mul_pow, sq_abs, hn] at prod
  rw [inner__smul_eq_mul_inner_2, nrm_smul_eq_mul_nrm, hn] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq - ξ * prod))

end CoreLib.NSEqGtElim
