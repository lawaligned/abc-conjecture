module

public import Arithmetic.CoreLib.ModP.StepSubEq
import Arithmetic.CoreLib.ModP.IntegrableEqGtStepToReal

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

namespace ValLatticeTotalOfEq
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {hM : M.totalOf = 1} (L : ValLatticeTotalOfEq M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem pushforwardDef_step_eq_step (s : K) (ξ : RFiltration L.S) (a : ℝ) : (L.pushforwardDefRFiltration s ξ).step a = L.ev s (ξ.step a) := rfl

theorem pushforwardDef_pushforwardMono_eq (s : K) (x : M.F) : L.pushforwardDefRFiltration s (L.pushforwardMonoSub x) = x :=
  RFiltration.ext (funext fun a => L.eq75 s (x.step a))

theorem integralStep_pushforwardMono_eq_zero (x : M.F) : L.integralStepTheorem (L.pushforwardMonoSub x) = 0 :=
  (lintegral_congr fun a => L.eqZero2 (x.step a)).trans lintegral_zero

private theorem pushforwardDef_zero_eq_zero (s : K) : L.pushforwardDefRFiltration s 0 = 0 := by
  ext a
  rw [pushforwardDef_step_eq_step, RFiltration.zero_rFiltration_step_zero, RFiltration.zero_rFiltration_step_zero, apply_ite (L.ev s), L.topEqTop, L.bot_eq_bot2]

private theorem integralStep_zero_eq_zero : L.integralStepTheorem 0 = 0 := by
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [RFiltration.zero_rFiltration_step_zero, apply_ite L.dg, L.botEq3.top, L.botEq3.bot, ite_self]

theorem pushforwardDef_smul_eq_smul (s : K) (c : ℝ≥0) (ξ : RFiltration L.S) : L.pushforwardDefRFiltration s (c • ξ) = c • L.pushforwardDefRFiltration s ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_smul', pushforwardDef_zero_eq_zero]
  · ext a
    rw [pushforwardDef_step_eq_step, RFiltration.smul_step_step hc, RFiltration.smul_step_step hc, pushforwardDef_step_eq_step]

theorem pushforwardDef_aux_eq_pushforwardDef (s : K) (c : ℝ) (ξ : RFiltration L.S) : L.pushforwardDefRFiltration s (ξ.aux30 c) = (L.pushforwardDefRFiltration s ξ).aux30 c := rfl

theorem nrm_pushforwardDef_eq_nrm (s : K) (ξ : RFiltration L.S) : nrm (L.pushforwardDefRFiltration s ξ) = nrm ξ := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ ξ ξ).2

private theorem inner__le_inner__pushforwardDef (s : K) (ξ ζ : RFiltration L.S) : inner_ ξ ζ ≤ inner_ (L.pushforwardDefRFiltration s ξ) (L.pushforwardDefRFiltration s ζ) :=
  (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ ξ ζ).1

theorem dist_pushforwardDef_le_dist (s : K) (ξ ζ : RFiltration L.S) : dist (L.pushforwardDefRFiltration s ξ) (L.pushforwardDefRFiltration s ζ) ≤ dist ξ ζ := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_pow_eq_pow_add, dist_pow_eq_pow_add, nrm_pushforwardDef_eq_nrm, nrm_pushforwardDef_eq_nrm]
  linarith [L.inner__le_inner__pushforwardDef s ξ ζ]

theorem stepSub_pushforwardDef_iff_stepSub (s : K) {ξ : RFiltration L.S} : StepSubEq (L.pushforwardDefRFiltration s ξ) R ↔ StepSubEq ξ R := by
  refine ⟨fun h => ⟨ValLattice.eq_top8 ?_, fun a ha => ValLattice.eq_bot10 ?_⟩, fun h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [totalOf, ← L.eq66 s, ← L.eq66 s, ← pushforwardDef_step_eq_step, h.1, L.topEqTop]
  · rw [← L.eq66 s, ← pushforwardDef_step_eq_step, h.2 a ha, ValLattice.val_bot]
  · rw [pushforwardDef_step_eq_step, h.1, L.topEqTop]
  · rw [pushforwardDef_step_eq_step, h.2 a ha, L.bot_eq_bot2]

theorem integralStep_smul_eq_mul (c : ℝ≥0) (ξ : RFiltration L.S) : L.integralStepTheorem (c • ξ) = c * L.integralStepTheorem ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', integralStep_zero_eq_zero, ENNReal.coe_zero, zero_mul]
  · have hc' : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 hc)
    have h := lintegral_map (μ := volume) (L.botEq3.measurable_eq_gt_step2 ξ) (measurable_mul_const (c : ℝ)⁻¹)
    rw [Real.map_volume_mul_right hc', lintegral_smul_measure, inv_inv, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal,
      smul_eq_mul] at h
    simp only [integralStepTheorem, RFiltration.smul_step_step hc, div_eq_mul_inv, h]

theorem integralStep_aux_eq_integralStep (c : ℝ) (ξ : RFiltration L.S) : L.integralStepTheorem (ξ.aux30 c) = L.integralStepTheorem ξ :=
  lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c

theorem integralStep_le_integralStep_add_integralStep {ξ ζ : RFiltration L.S} (hξ : StepSubEq ξ R) (hζ : StepSubEq ζ R) : L.integralStepTheorem (ξ ⊞₂ ζ) ≤ L.integralStepTheorem ξ + L.integralStepTheorem ζ :=
  L.botEq3.integral_step_le_integral_step_add_integral L.totalOfEqOne hξ hζ

private theorem sum_mem_inner__indic {ξ : RFiltration L.S} (hR : 0 ≤ R) (hξ : StepSubEq ξ R) (h₁ : L.integralStepTheorem ξ ≠ ∞) {y : L.S}
    (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, (inner_ (RFiltration.indic (L.ev s y)) (L.pushforwardDefRFiltration s ξ) - inner_ (RFiltration.indic y) ξ) ≤
      (L.integralStepTheorem ξ).toReal + 2 * R * (L.dg y).toReal := by
  have int : ∀ s, IntervalIntegrable (fun a => L.fn97 s (ξ.step a) y) volume (-R) R := fun s =>
    (intervalIntegrable_eq_gt_step_volume (L.pushforwardDefRFiltration s ξ) (L.ev s y) _ _).sub (intervalIntegrable_eq_gt_step_volume ξ y _ _)
  have eqGt8 : ∀ s, inner_ (RFiltration.indic (L.ev s y)) (L.pushforwardDefRFiltration s ξ) - inner_ (RFiltration.indic y) ξ = ∫ a in -R..R, L.fn97 s (ξ.step a) y := by
    intro s
    rw [inner__eq_inner_, inner__eq_inner_ _ ξ, ((L.stepSub_pushforwardDef_iff_stepSub s).2 hξ).inner__indic_eq2 hR, hξ.inner__indic_eq2 hR, L.eq66, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (intervalIntegrable_eq_gt_step_volume _ _ _ _)
        (intervalIntegrable_eq_gt_step_volume _ _ _ _)]
    rfl
  have hD := (integrable_eq_gt_step_toReal h₁).intervalIntegrable (a := -R) (b := R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) (hD.add (intervalIntegrable_const (c := (L.dg y).toReal)))
    (ae_restrict_of_ae ((step_ne2 h₁).mono fun a ha => by
      have := sum_mem_le_toReal ha hy T
      rw [Finset.sum_apply]
      linarith [(L.dg (ξ.step a ⊔ y)).toReal_nonneg, (L.dg (ξ.step a ⊓ y)).toReal_nonneg]))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add hD intervalIntegrable_const,
    integral_sub_step_toReal hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [eqGt8]
  linarith

theorem sum_mem_inner__pushforwardDef {ξ ζ : RFiltration L.S} (hR : 0 ≤ R) (hξ : StepSubEq ξ R) (hζ : StepSubEq ζ R) (h₁ : L.integralStepTheorem ξ ≠ ∞)
    (h₂ : L.integralStepTheorem ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (inner_ (L.pushforwardDefRFiltration s ξ) (L.pushforwardDefRFiltration s ζ) - inner_ ξ ζ) ≤ 2 * R * ((L.integralStepTheorem ξ).toReal + (L.integralStepTheorem ζ).toReal) := by
  have int : ∀ s, IntervalIntegrable (fun a => inner_ (RFiltration.indic (L.ev s (ξ.step a))) (L.pushforwardDefRFiltration s ζ) -
      inner_ (RFiltration.indic (ξ.step a)) ζ) volume (-R) R := fun s =>
    (RFiltration.intervalIntegrable_eq_gt_inner_ (L.pushforwardDefRFiltration s ξ) _ _ _).sub (RFiltration.intervalIntegrable_eq_gt_inner_ ξ _ _ _)
  have eqGt8 : ∀ s, inner_ (L.pushforwardDefRFiltration s ξ) (L.pushforwardDefRFiltration s ζ) - inner_ ξ ζ =
      ∫ a in -R..R, (inner_ (RFiltration.indic (L.ev s (ξ.step a))) (L.pushforwardDefRFiltration s ζ) - inner_ (RFiltration.indic (ξ.step a)) ζ) := by
    intro s
    have hs := (L.stepSub_pushforwardDef_iff_stepSub s).2 hξ
    rw [RFiltration.inner__eq_sub_mul hR hs.1 hs.2, RFiltration.inner__eq_sub_mul hR hξ.1 hξ.2, pushforwardDefRFiltration, pushforwardDefRFiltration, RFiltration.pushforward_average_eq_average, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (RFiltration.intervalIntegrable_eq_gt_inner_ _ _ _ _)
        (RFiltration.intervalIntegrable_eq_gt_inner_ _ _ _ _)]
    rfl
  have hD := ((integrable_eq_gt_step_toReal h₁).intervalIntegrable (a := -R) (b := R)).const_mul (2 * R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) ((intervalIntegrable_const (c := (L.integralStepTheorem ζ).toReal)).add hD)
    (ae_restrict_of_ae ((step_ne2 h₁).mono fun a ha => by
      rw [Finset.sum_apply]
      exact L.sum_mem_inner__indic hR hζ h₂ ha T))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add intervalIntegrable_const hD,
    intervalIntegral.integral_const_mul, integral_sub_step_toReal hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [eqGt8]
  linarith

theorem inner__pushforwardDef_sub_inner_ {ξ ζ : RFiltration L.S} (hν : Pred16 ν π) (hR : 0 ≤ R) (hξ : StepSubEq ξ R) (hζ : StepSubEq ζ R)
    (h₁ : L.integralStepTheorem ξ ≠ ∞) (h₂ : L.integralStepTheorem ζ ≠ ∞) :
    (𝔼 i, (inner_ (L.pushforwardDefRFiltration (ν i) ξ) (L.pushforwardDefRFiltration (ν i) ζ) - inner_ ξ ζ)) ≤
      π * (2 * R * ((L.integralStepTheorem ξ).toReal + (L.integralStepTheorem ζ).toReal)) :=
  hν.le_mul (f := fun s => inner_ (L.pushforwardDefRFiltration s ξ) (L.pushforwardDefRFiltration s ζ) - inner_ ξ ζ) (fun s => sub_nonneg.2 (L.inner__le_inner__pushforwardDef s ξ ζ))
    (L.sum_mem_inner__pushforwardDef hR hξ hζ h₁ h₂)

theorem dist_pushforwardDef_pow_le_mul_inner_ (s : K) (ξ ζ : RFiltration L.S) : dist (L.pushforwardDefRFiltration s (ξ ⊞₂ ζ)) (L.pushforwardDefRFiltration s ξ ⊞₂ L.pushforwardDefRFiltration s ζ) ^ 2 ≤
    2 * (inner_ (L.pushforwardDefRFiltration s ξ) (L.pushforwardDefRFiltration s ζ) - inner_ ξ ζ) := by
  have fn230 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := Convexity.dist_geodPt_pow_le_one_sub_mul ξ ζ ξ fn230
  have h₂ := Convexity.dist_geodPt_pow_le_one_sub_mul ξ ζ ζ fn230
  have cn := Convexity.dist_geodPt_pow_le_one_sub_mul (L.pushforwardDefRFiltration s ξ) (L.pushforwardDefRFiltration s ζ) (L.pushforwardDefRFiltration s (Convexity.mid ξ ζ)) fn230
  have l₁ := pow_le_pow_left₀ dist_nonneg (L.dist_pushforwardDef_le_dist s (Convexity.mid ξ ζ) ξ) 2
  have l₂ := pow_le_pow_left₀ dist_nonneg (L.dist_pushforwardDef_le_dist s (Convexity.mid ξ ζ) ζ) 2
  have e₁ := dist_pow_eq_pow_add ξ ζ
  have e₂ := dist_pow_eq_pow_add (L.pushforwardDefRFiltration s ξ) (L.pushforwardDefRFiltration s ζ)
  rw [nrm_pushforwardDef_eq_nrm, nrm_pushforwardDef_eq_nrm] at e₂
  rw [dist_self, dist_comm ξ (Convexity.geodPt _ _ _), ← Convexity.mid] at h₁
  rw [dist_self, dist_comm ζ (Convexity.geodPt _ _ _), dist_comm ζ ξ, ← Convexity.mid] at h₂
  rw [← Convexity.mid] at cn
  rw [box, box, pushforwardDef_smul_eq_smul, distSmulEq, mul_pow, NNReal.coe_ofNat]
  linarith

private theorem distPow_eq_pow_div (z : ι → M.F) (ξ : RFiltration L.S) :
    L.distPowDiv ν ϑ z ξ = (𝔼 i, nrm (z i) ^ 2) / 2 - L.inner_SubMul ν ϑ z ξ + nrm ξ ^ 2 / 2 := by
  simp only [distPowDiv, inner_SubMul, dist_pow_eq_pow_add, nrm_pushforwardDef_eq_nrm, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  ring

private theorem innerSub_sub_inner__le {z : ι → M.F} {ξ : RFiltration L.S} : L.NeAndNe ν ϑ z ξ ↔ L.integralStepTheorem ξ ≠ ∞ ∧
    ∀ ζ, L.integralStepTheorem ζ ≠ ∞ → L.inner_SubMul ν ϑ z ζ - inner_ ζ ξ ≤ L.inner_SubMul ν ϑ z ξ - nrm ξ ^ 2 := by
  refine and_congr_right fun _ => forall₂_congr fun ζ _ => ?_
  rw [distPow_eq_pow_div, distPow_eq_pow_div, dist_pow_eq_pow_add]
  constructor <;> intro h <;> linarith

private theorem inner__indic_top_eq_average {L : Type*} [ValLattice L] (x : RFiltration L) : inner_ (RFiltration.indic ⊤) x = x.average := by
  have e : (RFiltration.indic ⊤ : RFiltration L) = RFiltration.const 1 := by
    ext a
    rw [RFiltration.indic_step_eq_le, RFiltration.const_rFiltration_step_eq_le_top_bot]
    split_ifs with h₀ h₁
    exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]
  rw [e, RFiltration.inner__const_eq_mul, one_mul]

private theorem intervalIntegrable_eq_gt_inner__indic_step (s : K) (ξ : RFiltration L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => inner_ (RFiltration.indic (L.ev s (ξ.step c))) y) volume a b :=
  RFiltration.intervalIntegrable_eq_gt_inner_ (L.pushforwardDefRFiltration s ξ) y a b

omit [Nonempty ι] in
private theorem intervalIntegrable_eq_gt_step (z : ι → M.F) (ξ : RFiltration L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.fn225 ν z (ξ.step c)) volume a b := by
  simp only [fn225, Fintype.expect_eq_sum_div_card, inner__eq_inner_ (z _)]
  refine IntervalIntegrable.div_const ?_ _
  rw [← Finset.sum_fn]
  exact IntervalIntegrable.sum _ fun i _ => L.intervalIntegrable_eq_gt_inner__indic_step (ν i) ξ (z i) a b

omit [Nonempty ι] in
private theorem innerSub_eq_sub_mul (z : ι → M.F) {ξ : RFiltration L.S} (hR : 0 ≤ R) (hξ : StepSubEq ξ R) (h : L.integralStepTheorem ξ ≠ ∞) :
    L.inner_SubMul ν ϑ z ξ = -R * L.fn225 ν z ⊤ + ∫ a in -R..R, (L.fn225 ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have eqGt8 : ∀ i, inner_ (z i) (L.pushforwardDefRFiltration (ν i) ξ) =
      -R * inner_ (z i) (RFiltration.indic ⊤) + ∫ a in -R..R, inner_ (RFiltration.indic (L.ev (ν i) (ξ.step a))) (z i) := fun i => by
    have hs := (L.stepSub_pushforwardDef_iff_stepSub (ν i)).2 hξ
    rw [inner__eq_inner_, RFiltration.inner__eq_sub_mul hR hs.1 hs.2, inner__eq_inner_ (z i), inner__indic_top_eq_average]
    rfl
  rw [intervalIntegral.integral_sub (L.intervalIntegrable_eq_gt_step z ξ _ _)
    ((integrable_eq_gt_step_toReal h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    integral_sub_step_toReal hξ h, inner_SubMul, ← add_sub_assoc]
  simp only [eqGt8, fn225, L.topEqTop, Finset.expect_add_distrib, ← Finset.mul_expect, inner__eq_inner_ (z _) (RFiltration.indic (L.ev _ _))]
  simp only [Fintype.expect_eq_sum_div_card, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum fun i _ => L.intervalIntegrable_eq_gt_inner__indic_step (ν i) ξ (z i) _ _]

omit [Nonempty ι] in
private theorem innerSub_le_inner_ (h6 : 0 ≤ ϑ) {z : ι → M.F} {h : RFiltration L.S}
    (H : ∀ (ζ : RFiltration L.S) (A : ℝ≥0), StepSubEq ζ A → L.integralStepTheorem ζ ≠ ∞ → L.inner_SubMul ν ϑ z ζ ≤ inner_ h ζ) {ζ : RFiltration L.S}
    (hζ : L.integralStepTheorem ζ ≠ ∞) : L.inner_SubMul ν ϑ z ζ ≤ inner_ h ζ := by
  have ev : ∀ s, Continuous (L.pushforwardDefRFiltration s) := fun s =>
    (LipschitzWith.mk_one (L.dist_pushforwardDef_le_dist s)).continuous
  have cont : Continuous fun ξ => (𝔼 i, inner_ (z i) (L.pushforwardDefRFiltration (ν i) ξ)) - ϑ * (L.integralStepTheorem ζ).toReal := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact ((continuous_finsetSum _ fun i _ => (continuous_inner_ _).comp (ev _)).div_const _).sub continuous_const
  refine le_of_tendsto_of_tendsto' ((cont.tendsto ζ).comp (tendsto_eq_gt_aux_atTop ζ))
    (((continuous_inner_ h).tendsto ζ).comp (tendsto_eq_gt_aux_atTop ζ)) fun n => ?_
  refine le_trans ?_ (H _ n (StepSubEq.aux11 n ζ) (ne_top_of_le_ne_top hζ (integralStep_aux_le_integralStep n ζ)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (integralStep_aux_le_integralStep n ζ)) h6) _

theorem aux291 (hν : Pred16 ν π) (h6 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, StepSubEq (z i) R) : ∃ ξ, L.NeAndNe ν ϑ z ξ ∧ StepSubEq ξ R := by
  obtain ⟨h, hh, hle, heq⟩ := L.stepSub_and_ne_imp hν h6 hR hπ hz
  have top : L.fn225 ν z ⊤ = h.average := by
    have e := (heq (-R)).2
    rwa [hh.1, L.botEq3.top, ENNReal.toReal_zero, mul_zero, sub_zero, inner__indic_top_eq_average] at e
  have fin : L.integralStepTheorem h ≠ ∞ := by
    refine integralStep_ne hh (fun a => (heq a).1) ?_
    have int := ((L.intervalIntegrable_eq_gt_step (ν := ν) z h (-R) R).sub
      (RFiltration.intervalIntegrable_eq_gt_inner_ h h (-R) R)).div_const ϑ
    simpa only [← (heq _).2, sub_sub_cancel, mul_div_cancel_left₀ _ h6.ne'] using int
  have self : L.inner_SubMul ν ϑ z h = nrm h ^ 2 := by
    simp only [L.innerSub_eq_sub_mul z hR hh fin, ← inner__eq_nrm_pow2, RFiltration.inner__eq_sub_mul hR hh.1 hh.2, top, (heq _).2]
  refine ⟨h, L.innerSub_sub_inner__le.2 ⟨fin, fun ζ hζ => ?_⟩, hh⟩
  rw [self, sub_self, sub_nonpos, inner__eq_inner_]
  refine L.innerSub_le_inner_ h6.le (fun ζ A hA hζ => ?_) hζ
  rw [L.innerSub_eq_sub_mul z A.coe_nonneg hA hζ, inner__eq_inner_, RFiltration.inner__eq_sub_mul A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict (by linarith [A.coe_nonneg])
    ((L.intervalIntegrable_eq_gt_step z ζ _ _).sub ((integrable_eq_gt_step_toReal hζ).intervalIntegrable.const_mul ϑ))
    (RFiltration.intervalIntegrable_eq_gt_inner_ ζ h _ _) ?_)
  exact ae_restrict_of_ae ((step_ne2 hζ).mono fun a ha => hle _ ha)

variable {L} {z z' : ι → M.F} {ξ field47 : RFiltration L.S}

theorem NeAndNe.innerSub_eq_nrm_pow (h : L.NeAndNe ν ϑ z ξ) : L.inner_SubMul ν ϑ z ξ = nrm ξ ^ 2 := by
  obtain ⟨fin, h⟩ := L.innerSub_sub_inner__le.1 h
  have h₀ := h 0 (by rw [integralStep_zero_eq_zero]; exact ENNReal.zero_ne_top)
  have h₂ := h ((2 : ℝ≥0) • ξ) (by rw [integralStep_smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin)
  have e₀ : L.inner_SubMul ν ϑ z 0 = 0 := by simp [inner_SubMul, pushforwardDef_zero_eq_zero, integralStep_zero_eq_zero, inner__zero_eq_zero3]
  have e₂ : L.inner_SubMul ν ϑ z ((2 : ℝ≥0) • ξ) = 2 * L.inner_SubMul ν ϑ z ξ := by
    simp only [inner_SubMul, pushforwardDef_smul_eq_smul, integralStep_smul_eq_mul, inner__smul_eq_mul_inner_2, ← Finset.mul_expect, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_ofNat]
    ring
  rw [e₀, inner__zero_eq_zero4] at h₀
  rw [e₂, inner__smul_eq_mul_inner_, inner__eq_nrm_pow2, NNReal.coe_ofNat] at h₂
  linarith

theorem NeAndNe.innerSub_le_inner_2 (h : L.NeAndNe ν ϑ z ξ) {ζ : RFiltration L.S} (hζ : L.integralStepTheorem ζ ≠ ∞) : L.inner_SubMul ν ϑ z ζ ≤ inner_ ζ ξ := by
  linarith [(L.innerSub_sub_inner__le.1 h).2 ζ hζ, h.innerSub_eq_nrm_pow]

theorem NeAndNe.distPow_le_nrm_pow (h : L.NeAndNe ν ϑ z ξ) : L.distPowDiv ν ϑ z ξ ≤ (𝔼 i, nrm (z i) ^ 2) / 2 := by
  rw [distPow_eq_pow_div, h.innerSub_eq_nrm_pow]
  linarith [sq_nonneg (nrm ξ)]

theorem NeAndNe.subLe (h : L.NeAndNe ν ϑ z ξ) (h' : L.NeAndNe ν ϑ z' field47) : dist ξ field47 ≤ 𝔼 i, dist (z i) (z' i) := by
  have aux22 : (𝔼 i, (inner_ (z i) (L.pushforwardDefRFiltration (ν i) ξ) - inner_ (z' i) (L.pushforwardDefRFiltration (ν i) ξ) - inner_ (z i) (L.pushforwardDefRFiltration (ν i) field47) +
      inner_ (z' i) (L.pushforwardDefRFiltration (ν i) field47))) ≤ 𝔼 i, dist (z i) (z' i) * dist ξ field47 :=
    Finset.expect_le_expect fun i _ =>
      (inner__sub_inner__sub_inner__add_inner_ _ _ _ _).trans (mul_le_mul_of_nonneg_left (L.dist_pushforwardDef_le_dist _ _ _) dist_nonneg)
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul] at aux22
  have h₁ := h.innerSub_le_inner_2 h'.1
  have h₂ := h'.innerSub_le_inner_2 h.1
  have h₃ := h.innerSub_eq_nrm_pow
  have h₄ := h'.innerSub_eq_nrm_pow
  have sq : dist ξ field47 * dist ξ field47 ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ field47 := by
    rw [← sq, dist_pow_eq_pow_add]
    rw [inner__eq_inner_] at h₁
    simp only [inner_SubMul] at h₁ h₂ h₃ h₄
    linarith
  rcases (dist_nonneg (x := ξ) (y := field47)).eq_or_lt with e | pos
  · exact e.ge.trans (Finset.expect_nonneg fun i _ => dist_nonneg)
  · exact le_of_mul_le_mul_right sq pos

omit [Infinite K] in
private theorem dist_eq_dist13 (φ : M.toLatticeSystem.Hom M.toLatticeSystem) (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := M) (φ.app Unit A) = FinSystem.dimOf A)
    (x y : M.F) : dist (FinSystem.fn101 φ hφ x) (FinSystem.fn101 φ hφ y) = dist x y :=
  RFiltration.dist_pushforward_eq_dist2 _ _ _ (map_inf (φ.app Unit)) x y

private theorem stepSub_of_exists_rFiltration (L : ValLatticeTotalOfEq M hM) (φ : M.toLatticeSystem.Hom M.toLatticeSystem)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FinSystem.dimOf (M := M) (φ.app ι A) = FinSystem.dimOf A) :
    ∃ Ψ : RFiltration L.S → RFiltration L.S, Isometry Ψ ∧ (∀ ζ s, L.pushforwardDefRFiltration s (Ψ ζ) = FinSystem.fn101 φ (hφ Unit) (L.pushforwardDefRFiltration s ζ)) ∧
      (∀ ζ, L.integralStepTheorem (Ψ ζ) ≤ L.integralStepTheorem ζ) ∧ ∀ ζ R, StepSubEq ζ R → StepSubEq (Ψ ζ) R := by
  obtain ⟨ψ, fn94, x2, x3⟩ := L.push φ hφ
  refine ⟨RFiltration.pushforward (⟨ψ, OrderHomClass.mono ψ⟩ : L.S →o L.S) fn94 ψ.map_top',
    Isometry.of_dist_eq (RFiltration.dist_pushforward_eq_dist2 _ _ _ (map_inf ψ)), fun ζ s => RFiltration.ext (funext fun a => x2 s _),
    fun ζ => lintegral_mono fun a => x3 _, fun ζ R h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [RFiltration.pushforward_step_eq_step, h.1]; exact ψ.map_top'
  · rw [RFiltration.pushforward_step_eq_step, h.2 a ha]; exact ψ.map_bot'

theorem eq_of_exists_rFiltration (L : ValLatticeTotalOfEq M hM) (φ φ' : M.toLatticeSystem.Hom M.toLatticeSystem)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FinSystem.dimOf (M := M) (φ.app ι A) = FinSystem.dimOf A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FinSystem.dimOf (M := M) (φ'.app ι A) = FinSystem.dimOf A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : RFiltration L.S → RFiltration L.S, Isometry Ψ ∧ (∀ ζ s, L.pushforwardDefRFiltration s (Ψ ζ) = FinSystem.fn101 φ (hφ Unit) (L.pushforwardDefRFiltration s ζ)) ∧
      (∀ ζ, L.integralStepTheorem (Ψ ζ) ≤ L.integralStepTheorem ζ) ∧ (∀ ζ R, StepSubEq ζ R → StepSubEq (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : RFiltration L.S), 0 ≤ ϑ →
        L.NeAndNe ν ϑ z ζ → L.NeAndNe ν ϑ (fun i => FinSystem.fn101 φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, range⟩ := L.stepSub_of_exists_rFiltration φ hφ
  obtain ⟨h8, -, h9, h10, -⟩ := L.stepSub_of_exists_rFiltration φ' hφ'
  refine ⟨Ψ, iso, ev, dg, range, fun ν ϑ z ζ ζ' h6 h h' => ?_⟩
  have back : ∀ x, FinSystem.fn101 φ' (hφ' Unit) (FinSystem.fn101 φ (hφ Unit) x) = x := fun x =>
    RFiltration.ext (funext fun a => inv _)
  have h₁ : L.distPowDiv ν ϑ (fun i => FinSystem.fn101 φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.distPowDiv ν ϑ z ζ := by
    simp only [distPowDiv, ev, dist_eq_dist13]
    gcongr
    exacts [h.1, dg ζ]
  have h₂ : L.distPowDiv ν ϑ z (h8 ζ') ≤ L.distPowDiv ν ϑ (fun i => FinSystem.fn101 φ (hφ Unit) (z i)) ζ' := by
    simp only [distPowDiv, h9, ← dist_eq_dist13 φ' (hφ' Unit) (FinSystem.fn101 φ (hφ Unit) _), back]
    gcongr
    exacts [h'.1, h10 ζ']
  have h₃ := h.2 (h8 ζ') (ne_top_of_le_ne_top h'.1 (h10 ζ'))
  have h₄ := h'.2 (Ψ ζ) (ne_top_of_le_ne_top h.1 (dg ζ))
  have h₅ : dist (Ψ ζ) ζ' ^ 2 ≤ 0 := by linarith [sq_nonneg (dist (h8 ζ') ζ)]
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h₅.antisymm (sq_nonneg _)))).symm

end ValLatticeTotalOfEq

end CoreLib.ModP
