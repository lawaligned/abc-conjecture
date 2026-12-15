module

public import Mathlib

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace CoreLib

private def zero3 (s b : ℝ) : ℝ := (if b ≤ s then 1 else 0) - if b < 0 then 1 else 0

private theorem zero_eq_zero11 (s : ℝ) : zero3 s = fun b => (Icc 0 s).indicator 1 b - (Ioo s 0).indicator 1 b := by
  funext b
  simp only [zero3, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem abs_zero_abs_eq_ioc_zero_indicator (s b : ℝ) : |zero3 s b| = (Icc 0 s).indicator 1 b + (Ioo s 0).indicator 1 b := by
  simp only [zero3, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem integrable_icc_indicator_one (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

private theorem integrable_ioo_indicator_one (a b : ℝ) : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo

private theorem integral_zero_eq (s : ℝ) : ∫ b, zero3 s b = s := by
  rw [zero_eq_zero11, integral_sub (integrable_icc_indicator_one _ _) (integrable_ioo_indicator_one _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_zero_abs_eq_abs (s : ℝ) : ∫ b, |zero3 s b| = |s| := by
  simp only [abs_zero_abs_eq_ioc_zero_indicator]
  rw [integral_add (integrable_icc_indicator_one _ _) (integrable_ioo_indicator_one _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integrable_eq_gt_zero (hX : Measurable X) (int : Integrable X μ) :
    Integrable (fun q : Ω × ℝ => zero3 (X q.1) q.2) (μ.prod volume) := by
  have field91 : Measurable fun q : Ω × ℝ => zero3 (X q.1) q.2 := by
    refine Measurable.sub ?_ ?_
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff field91.aestronglyMeasurable).2 ⟨.of_forall fun ω => ?_, ?_⟩
  · simp only [zero_eq_zero11]
    exact (integrable_icc_indicator_one _ _).sub (integrable_ioo_indicator_one _ _)
  · simpa only [Real.norm_eq_abs, integral_abs_zero_abs_eq_abs] using int.abs

private theorem real_abs_le_sub (hX : Measurable X) (b : ℝ) :
    μ.real {ω | b ≤ X ω} - (if b < 0 then 1 else 0) = ∫ ω, zero3 (X ω) b ∂μ := by
  have hm : MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have e : (fun ω => if b ≤ X ω then (1 : ℝ) else 0) = {ω | b ≤ X ω}.indicator 1 := by
    funext ω
    simp [indicator]
  simp only [zero3]
  rw [integral_sub (e ▸ (integrable_const 1).indicator hm) (integrable_const _), e, integral_indicator_one hm,
    integral_const, probReal_univ, one_smul]

theorem integrable_eq_gt_real (hX : Measurable X) (int : Integrable X μ) :
    Integrable fun b => μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0 := by
  simp only [real_abs_le_sub hX]
  exact (integrable_eq_gt_zero hX int).integral_prod_right

theorem integral_real_abs_le (hX : Measurable X) (int : Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [real_abs_le_sub hX]
  rw [← integral_integral_swap (integrable_eq_gt_zero hX int)]
  simp only [integral_zero_eq]

end CoreLib
