module

public import Arithmetic.CoreLib.ProjLine.ProjLineCoreLib
import Arithmetic.CoreLib.ProjLine.DistProjLineLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

private theorem tendsto_eq_gt_inner__cofinite_inner_ (ξ η : DefEqEq Λ M) :
    Tendsto (fun s => inner_ (ξ.eq20 s) (η.eq20 s)) cofinite (𝓝 (inner_ ξ η)) :=
  RFiltration.tendsto_eq_gt_inner__pushforward_inner_ (L' := M.Sub Unit) (l := cofinite) Pred36.ev Pred36.eq66 Pred36.top_pred_one_eq
    (fun x y => Pred36.tendsto_eq_gt5 x y) ξ η

namespace Struct21
variable (c c' : Struct21 M) (f : ℕ)
theorem projLine_eq_pointOf (s : OnePoint K) : (c.projLineCoreLib Λ f).eq20 s = c.eq20 (pointOf (Λ.fn21 f s)) := rfl
theorem inner__projLine_eq_limUnder : inner_ (c.projLineCoreLib Λ f) (c'.projLineCoreLib Λ f) = c.limUnderCofiniteEq c' :=
  tendsto_nhds_unique (tendsto_eq_gt_inner__cofinite_inner_ _ _)
    ((c.tendsto_onePoint_eq_gt5 c').comp (Function.LeftInverse.injective (Λ.eq196 f)).tendsto_cofinite)
theorem eqEq_projLine_eq_eqEq (s : OnePoint K) (z : M.F) :
    DefEqEq.eqEq3 s z (c.projLineCoreLib Λ f) = c.eqEq3 (ptMatrix (Λ.fn21 f s)) (Λ.Q f • z) / Λ.Q f := by
  have const : ∀ S, (SatIsSaturatedNamespace.const S).eqEqPtMatrixSmul Λ f s z = Pred36.eqEq3 s z (Pred36.fn274 Λ S) := fun S => by
    rw [← Pred36.eqEq_gen_eq_eqEq s z f _ (SatIsSaturatedNamespace.const_bddAbove_and_const S).1, NSAnd6.gen_eq2 rfl]
  have top : Pred36.eqEq3 s z (⊤ : Pred36 Λ M) = z.average := by rw [← Pred36.top_sub_unit_eq, Pred36.eqEq_eq_inner_, RFiltration.inner__indic_top_eq_average]
  have step : ∀ a, Pred36.eqEq3 s z ((c.projLineCoreLib Λ f).step a) = (c.step a).eqEqPtMatrixSmul Λ f s z := fun a =>
    Pred36.eqEq_gen_eq_eqEq s z f _ (c.deg a)
  have int := NSAnd6.integrable_eq_gt_step4 c (·.eqEqPtMatrixSmul Λ f s z) (by rw [const, Pred36.eqEq_eq_inner_, RFiltration.indic_bot_eq_zero, inner__zero_eq_zero4])
  rw [const, Pred36.top_sub_unit_eq] at int
  rw [DefEqEq.eqEq3, RFiltration.integralIoi_eq_integral_step_sub_le_zero (by simpa only [step] using int), Struct21.eqEq3, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  have hQ : (Λ.Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (Λ.zero_lt26 f).ne'
  simp only [step, top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false, RFiltration.smul_average_eq_mul, sub_div, ite_div, zero_div,
    mul_div_cancel_left₀ _ hQ, SatIsSaturatedNamespace.eqEqPtMatrixSmul]
theorem projLine_neDef_and_projLine : (c.projLineCoreLib Λ f).NeDefDefEq ∧ (c.projLineCoreLib Λ f).fn179 ≤ c.fn179 / Λ.Q f := by
  have le : (c.projLineCoreLib Λ f).integralStepDef ≤ ENNReal.ofReal (c.fn179 / Λ.Q f) := by
    rw [Struct21.fn179, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((NSAnd6.integrable_eq_gt_step5 c).div_const _)
      (.of_forall fun a => div_nonneg (c.step a).zero_le60 (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => Pred36.gen_le_ofReal_div f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le,
    ENNReal.toReal_le_of_le_ofReal (div_nonneg c.zero_le60 (Λ.Q f).coe_nonneg) le⟩
end Struct21
namespace DefEqEq
variable (ξ η : DefEqEq Λ M) (s : OnePoint K) (z z' : M.F)
theorem and14 {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : Struct21 M, dist ξ (c.projLineCoreLib Λ f) ≤ ε ∧ dist η (c'.projLineCoreLib Λ f) ≤ ε := by
  obtain ⟨f, hf, ⟨c, hc⟩, c', hc'⟩ := ((eventually_ge_atTop f₀).and
    ((NSAnd6.dist_projLine_le ξ hε).and (NSAnd6.dist_projLine_le η hε))).exists
  exact ⟨f, hf, c, c', hc, hc'⟩
theorem dist_projLine_le_and2 (h : ξ.NeDefDefEq) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : Struct21 M, dist ξ (c.projLineCoreLib Λ f) ≤ ε ∧ c.fn179 / Λ.Q f ≤ ξ.fn179 + ε :=
  ((eventually_ge_atTop f₀).and (NSAnd6.dist_projLine_le_and_div_le_add h hε)).exists
theorem integralStep_le_liminf_eq (x : ℕ → DefEqEq Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.integralStepDef ≤ liminf (fun n => (x n).integralStepDef) atTop :=
  le_of_forall_lt_imp_le_of_dense fun c hc => le_liminf_of_le (by isBoundedDefault)
    ((h.eventually (NSAnd6.lowerSemicontinuous_integralStep_defEq_imp ξ c hc)).mono fun _ => le_of_lt)
theorem lawOn_eq_lawOn9 : (ξ.eq20 s).lawOn = ξ.lawOn := RFiltration.pushforward_lawOn_eq_lawOn ..
theorem nrm_eq_nrm14 : nrm (ξ.eq20 s) = nrm ξ := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ ξ ξ).2
theorem smul_eq_smul38 (a : ℝ≥0) : (a • ξ).eq20 s = a • ξ.eq20 s := RFiltration.pushforward_smul_eq_smul ..
theorem inner__le_inner_6 : inner_ ξ η ≤ inner_ (ξ.eq20 s) (η.eq20 s) := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ ξ η).1
theorem dist2 : dist (ξ.eq20 s) (η.eq20 s) ≤ dist ξ η :=
  ((RFiltration.lipschitzWith_one_pushforward (Pred36.ev s) (Pred36.eq66 s) (Pred36.top_pred_one_eq s)).dist_le_mul ξ η).trans_eq (by simp)
theorem tendsto_eq_gt_inner__cofinite_inner_ : Tendsto (fun s => inner_ (ξ.eq20 s) (η.eq20 s)) cofinite (𝓝 (inner_ ξ η)) :=
  ProjLine.tendsto_eq_gt_inner__cofinite_inner_ ξ η
theorem eq499 (h : inner_ (ξ.eq20 s) (η.eq20 s) ≤ inner_ ξ η) : eq20 (ξ ⊞₂ η) s = ξ.eq20 s ⊞₂ η.eq20 s :=
  RFiltration.pushforward_eq_pushforward _ _ _ ξ η (h.antisymm (inner__le_inner_6 ξ η s))
theorem eq454 (h : ∀ s, ξ.eq20 s = η.eq20 s) : ξ = η :=
  RFiltration.ext (funext fun a => Pred36.ext fun s => congrArg (·.step a) (h s))
theorem eq556 : (fn274 Λ z).eq20 s = z := rfl
theorem inner__eq_inner_13 : inner_ (fn274 Λ z) (fn274 Λ z') = inner_ z z' := RFiltration.inner__pushforward_eq_inner_2 _ _ _ Pred36.eq559 z z'
theorem smul_eq_smul35 (a : ℝ≥0) : fn274 Λ (a • z) = a • fn274 Λ z := RFiltration.pushforward_smul_eq_smul ..
theorem integralStep_eq_zero : (fn274 Λ z).integralStepDef = 0 := (lintegral_congr fun a => Pred36.eqZero2 (z.step a)).trans lintegral_zero
end DefEqEq
end ProjLine
end CoreLib
