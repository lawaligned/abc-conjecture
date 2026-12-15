module

public import Arithmetic.CoreLib.VarPath.NormPowEqInnerOnImports
import Arithmetic.CoreLib.NSAbsSubZero.TendstoEqGtIntegralAtTopIntegral
import Arithmetic.CoreLib.NSAbsSubZero.TendstoEqGtProd
import Arithmetic.CoreLib.NSAbsSubZero.MemLp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

def FinsetImpPos.Zero6 (W : ℕ → FinsetImpPos) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
def FinsetImpPos.lawOn (W : FinsetImpPos) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : W.s => μ).map fun ω => ∑ c : W.s, W.w c • ω c

section Sec76
open ProbabilityTheory NSAbsSubZero
variable (W : FinsetImpPos) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

private theorem eq_gt_sum_smul_of_measurable : Measurable fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c := by
  fun_prop

private theorem isProbabilityMeasure_lawOn : IsProbabilityMeasure (W.lawOn μ) := by
  unfold FinsetImpPos.lawOn
  infer_instance

private theorem memLp_lawOn (h2 : MemLp id 2 μ) : MemLp id 2 (W.lawOn μ) := by
  rw [FinsetImpPos.lawOn, memLp_map_measure_iff aestronglyMeasurable_id (eq_gt_sum_smul_of_measurable W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).const_smul (W.w c)

private theorem charFunDual_lawOn_eq_prod (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.lawOn μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [← Finset.prod_coe_sort, charFunDual_apply, FinsetImpPos.lawOn,
    integral_map (eq_gt_sum_smul_of_measurable W).aemeasurable (by fun_prop)]
  simp_rw [charFun_map_eq_charFunDual_smul, charFunDual_apply, ← integral_fintype_prod_eq_prod, map_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp

private theorem integral_eq_zero (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  have hint : Integrable (fun z : ℝ × ℝ => z) μ := h2.integrable one_le_two
  rw [L.integral_comp_comm hint, h0, map_zero]

private theorem integral_pow_lawOn_eq (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.lawOn μ = ∫ z, L z ^ 2 ∂μ := by
  have hL (c : W.s) : MemLp (fun z => W.w c * L z) 2 μ := (memLp4 h2 L).const_mul _
  have x2 : ∫ ω, ∑ c : W.s, W.w c * L (ω c) ∂Measure.pi (fun _ : W.s => μ) = 0 := by
    have hint (c : W.s) : Integrable (fun ω : W.s → ℝ × ℝ => W.w c * L (ω c)) (Measure.pi fun _ : W.s => μ) :=
      ((hL c).comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).integrable one_le_two
    rw [integral_finsetSum _ fun c _ => hint c]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : W.s => μ) (f := L) (by fun_prop),
      integral_eq_zero h2 h0, mul_zero]
  have h6 : Var[fun ω => ∑ c : W.s, W.w c * L (ω c); Measure.pi fun _ : W.s => μ] =
      ∑ c : W.s, W.w c ^ 2 * Var[L; μ] := by
    simpa only [Finset.sum_fn, variance_const_mul] using variance_sum_pi hL
  rw [variance_of_integral_eq_zero (Measurable.aemeasurable (by fun_prop)) x2, ← Finset.sum_mul,
    Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul,
    variance_of_integral_eq_zero (by fun_prop) (integral_eq_zero h2 h0 L)] at h6
  rw [FinsetImpPos.lawOn, integral_map (eq_gt_sum_smul_of_measurable W).aemeasurable (by fun_prop), ← h6]
  simp

private theorem tendsto_eq_gt_charFunDual {W : ℕ → FinsetImpPos} (hW : FinsetImpPos.Zero6 W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).lawOn μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : AEMeasurable L μ := L.continuous.aemeasurable
  have hL2 : MemLp id 2 (μ.map L) := (memLp_map_measure_iff aestronglyMeasurable_id hL).2 (memLp4 h2 L)
  have x2 : ∫ x, x ∂μ.map L = 0 := by
    rw [integral_map hL (by fun_prop), integral_eq_zero h2 h0]
  have ho := eq_gt_charFun_sub (μ.map L) hL2 x2
  rw [integral_map hL (by fun_prop)] at ho
  have hw : ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, |(W i).w c| ≤ ε := fun ε hε =>
    (hW ε hε).mono fun i hi c hc => (abs_of_pos ((W i).pos c hc)).trans_le (hi c hc)
  simpa only [charFunDual_lawOn_eq_prod] using tendsto_eq_gt_prod (fun i => (W i).sq) hw norm_charFun_le_one
    (integral_nonneg fun z => sq_nonneg (L z)) ho

end Sec76

theorem FinsetImpPos.Zero6.tendsto_eq_gt_integral_of_exists_pow {W : ℕ → FinsetImpPos} (hW : FinsetImpPos.Zero6 W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).lawOn μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hq, hr⟩ := NSAbsSubZero.pow_eq_and_mul fun s t =>
    (integral_nonneg fun z => sq_nonneg _).trans_eq (NSAbsSubZero.integral_mul_one_add h2 s t)
  refine ⟨p, q, r, hp, hq, hr, fun f C hf hC => ?_⟩
  have (i : ℕ) : IsProbabilityMeasure ((W i).lawOn μ) := isProbabilityMeasure_lawOn (W i)
  have hchar (L : StrongDual ℝ (ℝ × ℝ)) : Tendsto (fun i => charFunDual ((W i).lawOn μ) L) atTop
      (𝓝 (charFunDual (NSAbsSubZero.gaussianRealZeroOneProdGaussianReal p q r) L)) := by
    have hQ : (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 = ∫ z, L z ^ 2 ∂μ := by
      rw [integral_congr_ae (ae_of_all _ fun z => congrArg (· ^ 2) (NSAbsSubZero.eq_one_zero_mul L z)),
        NSAbsSubZero.integral_mul_one_add h2, ← hp, ← hq, ← hr]
      ring
    rw [NSAbsSubZero.charFunDual_gaussianReal_eq_cexp, hQ]
    exact tendsto_eq_gt_charFunDual hW h2 h0 L
  have hbound (i : ℕ) : ∫ z, f z ^ 2 ∂(W i).lawOn μ ≤ 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
    have h₁ : ∫ z, z.1 ^ 2 ∂(W i).lawOn μ = ∫ z, z.1 ^ 2 ∂μ :=
      integral_pow_lawOn_eq (W i) h2 h0 (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h₂ : ∫ z, z.2 ^ 2 ∂(W i).lawOn μ = ∫ z, z.2 ^ 2 ∂μ :=
      integral_pow_lawOn_eq (W i) h2 h0 (ContinuousLinearMap.snd ℝ ℝ ℝ)
    rw [← h₁, ← h₂]
    exact NSAbsSubZero.integral_pow_le_mul (memLp_lawOn (W i) h2) hf hC
  rw [← NSAbsSubZero.integral_gaussianReal_eq_integral_mul_one_mul p q r hf]
  exact NSAbsSubZero.tendsto_eq_gt_integral_atTop_integral (NSAbsSubZero.tendsto_eq_gt_integral2 hchar) hf
    (fun i => NSAbsSubZero.memLp3 (memLp_lawOn (W i) h2) hf hC)
    (NSAbsSubZero.memLp3 (NSAbsSubZero.memLp_gaussianReal p q r) hf hC) hbound

end CoreLib
