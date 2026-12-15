module

public import Arithmetic.CoreLib.RFiltration.RealIciEqStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace CoreLib.NSAbsSubAbs
open ModularVal RFiltration
variable {L : Type*} [ValLattice L]

theorem joint_ici_iio_eq_rel_step (x y : RFiltration L) (a b : ℝ) :
    joint x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have h := measureReal_union (μ := joint x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, joint_real_ici_univ, joint_real_ici_eq_step] at h
  rw [rel, h, add_sub_cancel_right, ofReal_measureReal]

theorem measurable_eq_gt_rel (x y : RFiltration L) (r : ℝ) : Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => ModularVal.le79 (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step (a - r)) := fun a b h =>
    ModularVal.le79 (inf_le_inf (x.anti h) (y.anti (sub_le_sub_right h r)))
  exact m₁.measurable.sub m₂.measurable

theorem integral_ofReal_rel_step (x y : RFiltration L) (r : ℝ) : ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂joint x y := by
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ q.2.1 ∧ q.2.2 < q.1 - r} := by measurability
  have swap := (Measure.prod_apply (μ := volume) (ν := joint x y) hs).symm.trans (Measure.prod_apply_symm hs)
  simp only [← joint_ici_iio_eq_rel_step]
  refine swap.trans (lintegral_congr fun p => ?_)
  rw [show p.1 - p.2 - r = p.1 - (p.2 + r) by ring, ← Real.volume_Ioc]
  congr 1
  ext a
  simp [and_comm, lt_sub_iff_add_lt]

theorem memLp_eq_gt_one_sub_joint (x y : RFiltration L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (joint x y) :=
  (memLp_eq_gt_one x y).sub (memLp_eq_gt_joint x y)

theorem integrable_eq_gt_max_sub_zero (x y : RFiltration L) (r : ℝ) : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (joint x y) :=
  (((memLp_eq_gt_one_sub_joint x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem ofReal_integral_max_one (x y : RFiltration L) (r : ℝ) : ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂joint x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂joint x y := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_eq_gt_max_sub_zero x y r) (.of_forall fun p => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]

theorem integrable_eq_gt_rel2 (x y : RFiltration L) (r : ℝ) : Integrable fun a => rel (x.step a) (y.step (a - r)) := by
  refine ⟨(measurable_eq_gt_rel x y r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun a => zero_le_rel _ _), integral_ofReal_rel_step, ← ofReal_integral_max_one]
  exact ENNReal.ofReal_lt_top

theorem zero_le63 (x y : RFiltration L) (r : ℝ) : 0 ≤ fn87 x y r := integral_nonneg fun _ => zero_le_rel _ _

theorem ofReal_eq_rel (x y : RFiltration L) (r : ℝ) :
    ENNReal.ofReal (fn87 x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_eq_gt_rel2 x y r) (.of_forall fun _ => zero_le_rel _ _)

theorem eq_sub (x y : RFiltration L) (r : ℝ) : fn87 x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂joint x y := by
  refine (ENNReal.ofReal_eq_ofReal_iff (zero_le63 x y r) (integral_nonneg fun p => le_max_right _ _)).1 ?_
  rw [ofReal_eq_rel, integral_ofReal_rel_step]
  exact (ofReal_integral_max_one x y r).symm

theorem antitone8 (x y : RFiltration L) : Antitone (fn87 x y) := fun r r' h =>
  integral_mono (integrable_eq_gt_rel2 x y r') (integrable_eq_gt_rel2 x y r) fun a =>
    rel_le_rel3 _ (y.anti (sub_le_sub_left h a))

theorem integral_ioi_zero_ofReal (u : ℝ) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  have cut : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ∫⁻ r in Ioc (0:ℝ) (max u 0), ENNReal.ofReal (u - r) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right u 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    exact fun r hr => ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((le_max_left u 0).trans (le_of_lt hr)))
  rcases le_total u 0 with h | h
  · simp [cut, h]
  · rw [cut, max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
      ← intervalIntegral.integral_of_le h]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring

theorem integrable_eq_gt_max_one_sub_zero (x y : RFiltration L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (joint x y) :=
  (memLp_eq_gt_one_sub_joint x y).pos_part.integrable_sq.div_const 2

theorem integral_ioi_zero_ofReal_eq_ofReal_integral (x y : RFiltration L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (fn87 x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂joint x y) := by
  simp only [ofReal_eq_rel, integral_ofReal_rel_step]
  rw [lintegral_lintegral_swap (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (integrable_eq_gt_max_one_sub_zero x y) (.of_forall fun p => by positivity)]
  simp only [integral_ioi_zero_ofReal]

theorem integrableOn_ioi_zero3 (x y : RFiltration L) : IntegrableOn (fn87 x y) (Ioi 0) := by
  refine ⟨(antitone8 x y).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (zero_le63 x y)), integral_ioi_zero_ofReal_eq_ofReal_integral]
  exact ENNReal.ofReal_lt_top

theorem integral_ioi_zero_eq (x y : RFiltration L) :
    ∫ r in Ioi (0:ℝ), fn87 x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂joint x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (zero_le63 x y)) (integral_nonneg fun p => by positivity),
    ← integral_ioi_zero_ofReal_eq_ofReal_integral, ofReal_integral_eq_lintegral_ofReal (integrableOn_ioi_zero3 x y) (.of_forall (zero_le63 x y))]

theorem sqrtMul_pow_eq_mul (x y : RFiltration L) :
    sqrtMulIntegral x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), fn87 x y r) + ∫ r in Ioi (0:ℝ), fn87 y x r) := by
  rw [sqrtMulIntegral, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (zero_le63 _ _ _) (zero_le63 _ _ _))),
    integral_add (integrableOn_ioi_zero3 x y) (integrableOn_ioi_zero3 y x)]

theorem sqrtMul_pow_eq_integral_one_sub_pow (x y : RFiltration L) : sqrtMulIntegral x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂joint x y := by
  have int := integrable_eq_gt_max_one_sub_zero y x
  rw [joint_eq_joint_map x y] at int
  have integralIn2 : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (joint x y) := int.comp_measurable measurable_swap
  rw [sqrtMul_pow_eq_mul, integral_ioi_zero_eq, integral_ioi_zero_eq, joint_eq_joint_map x y, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_eq_gt_max_one_sub_zero x y) integralIn2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rcases le_total p.1 p.2 with h | h
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

end CoreLib.NSAbsSubAbs
