module

public import Arithmetic.CoreLib.ProjLine.EqEqProjLineSubEqEqProjLineSubEqEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity ModularVal
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace NSAux20

variable (ξ η : DefEqEq Λ M) (s : OnePoint K) (z z' : M.F) (x : Pred36 Λ M)

section Density
@[reducible] local instance metricSpacePredInst : MetricSpace (Pred36 Λ M) := ModularVal.distEqSpread

private theorem continuous3 {Y : Type*} [PseudoMetricSpace Y] {F : Pred36 Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(spread x y)) : Continuous F := continuous_iff_continuousAt.2 fun y => by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun x => h x y) ?_)
  have lim : Tendsto (fun x => spread x y) (𝓝 y) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  simpa using lim.sqrt.const_mul C

private theorem continuous_eqEq_pred_imp : Continuous (Pred36.eqEq3 s z : Pred36 Λ M → ℝ) := continuous3 (nrm z) fun x y =>
  abs_sub_le_iff.2 ⟨Pred36.eqEq_sub_eqEq_le3 s z x y, spread_eq_spread2 x y ▸ Pred36.eqEq_sub_eqEq_le3 s z y x⟩

private theorem continuous_indic_pred_imp : Continuous (RFiltration.indic : Pred36 Λ M → DefEqEq Λ M) := continuous3 1 fun x y => by
  rw [← RFiltration.dist_indic_pow_eq_spread, Real.sqrt_sq dist_nonneg, one_mul]

private theorem le148 {F G : Pred36 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : Struct21 M), c.projLineCoreLib Λ f = RFiltration.indic x → F x ≤ G x) (x : Pred36 Λ M) : F x ≤ G x := by
  refine (isClosed_le hF hG).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔟, -, fin, -, imp2, -⟩ := Pred36.spread_gen_le_and_spread_gen_le x x (half_pos hε)
  exact ⟨_, h _ f _ (stepEq_projLine_eq_indic 𝔟 fin f), imp2.trans_lt (half_lt_self hε)⟩

theorem inner__indic_le_eqEq : inner_ (RFiltration.indic x) (DefEqEq.fn274 Λ z) ≤ Pred36.eqEq3 s z x := by
  refine le148 (continuous_eq_gt_inner__one.comp (continuous_indic_pred_imp.prodMk continuous_const)) (continuous_eqEq_pred_imp s z)
    (fun x f c e => ?_) x
  have := eqEq_projLine_add_inner_ (Λ := Λ) c f s 0 z
  rwa [e, zero_eq10, eqEq_indic_eq, eqEq_indic_eq, Pred36.eqEq_zero_eq_zero2, zero_add, inner__eq_inner_] at this

theorem eqEq_le_inner__indic : Pred36.eqEq3 s z x ≤ inner_ (RFiltration.indic (x.1 s)) z := by
  have fib : ∀ x : Pred36 Λ M, DefEqEq.eq20 (RFiltration.indic x) s = RFiltration.indic (x.1 s) := fun x => RFiltration.pushforward_indic_eq_indic ..
  have cont : Continuous fun x : Pred36 Λ M => DefEqEq.eq20 (RFiltration.indic x) s :=
    (RFiltration.lipschitzWith_one_pushforward (Pred36.ev s) (Pred36.eq66 s) (Pred36.top_pred_one_eq s)).continuous.comp continuous_indic_pred_imp
  rw [← fib]
  refine le148 (continuous_eqEq_pred_imp s z) (continuous_eq_gt_inner__one.comp (cont.prodMk continuous_const)) (fun x f c e => ?_) x
  have := eqEq_projLine_le_inner_ (Λ := Λ) c f s z
  rwa [e, eqEq_indic_eq, inner__eq_inner_] at this

theorem eqEq_sub_eqEq_le_dist_mul_nrm : Pred36.eqEq3 s z x - Pred36.eqEq3 s z' x ≤ dist z z' * nrm (RFiltration.indic x) := by
  refine le148 ((continuous_eqEq_pred_imp s z).sub (continuous_eqEq_pred_imp s z'))
    ((continuous_indic_pred_imp.dist continuous_const).const_mul _) (fun x f c e => ?_) x
  have := eqEq_projLine_sub_eqEq (Λ := Λ) c f s z z'
  rwa [e, eqEq_indic_eq, eqEq_indic_eq] at this
end Density

theorem continuous_eq_gt_eqEq2 : Continuous fun z : M.F => Pred36.eqEq3 s z x := by
  refine (LipschitzWith.of_le_add_mul' (nrm (RFiltration.indic x)) fun z z' => ?_).continuous
  linarith [eqEq_sub_eqEq_le_dist_mul_nrm s z z' x]

theorem measurable_eq_gt_step2 : Measurable fun a => Pred36.eqEq3 s z (ξ.step a) := by
  have inner_Inner_ : ∀ {y y' : M.F}, y ≤ y' → Measurable fun a => Pred36.eqEq3 s y' (ξ.step a) - Pred36.eqEq3 s y (ξ.step a) :=
    fun h => Antitone.measurable fun a b hab => by linarith [Pred36.eqEq_sub_eqEq_le_eqEq_sub_eqEq s (ξ.anti hab) h]
  simpa [Pred36.eqEq_zero_eq_zero2] using (inner_Inner_ (le_sup_right : 0 ≤ z ⊔ 0)).fun_sub (inner_Inner_ (le_sup_left : z ≤ z ⊔ 0))

theorem integrable_sub_eqEq : Integrable (RFiltration.sub4 (Pred36.eqEq3 s z) ξ) := by
  refine RFiltration.integrable_sub (measurable_eq_gt_step2 ξ s z) ?_ ?_
    fun a => ⟨inner__indic_le_eqEq s z _, eqEq_le_inner__indic s z _⟩
  · simpa only [eqEq_top_pred_eq_average, DefEqEq.fn274, RFiltration.pushforward_average_eq_average] using RFiltration.integrable_eq_gt3 ξ (DefEqEq.fn274 Λ z)
  · simpa only [eqEq_top_pred_eq_average] using! RFiltration.integrable_eq_gt3 (ξ.eq20 s) z

private theorem aux488 {z₁ z z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |RFiltration.sub4 (Pred36.eqEq3 s z) ξ a| ≤ |RFiltration.sub4 (Pred36.eqEq3 s z₁) ξ a| + |RFiltration.sub4 (Pred36.eqEq3 s z₂) ξ a| := by
  simp only [RFiltration.sub4]
  split_ifs
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      |>.trans_eq (add_comm _ _)
    · linarith [Pred36.eqEq_sub_eqEq_le_eqEq_sub_eqEq s (le_top : ξ.step a ≤ ⊤) h₂]
    · linarith [Pred36.eqEq_sub_eqEq_le_eqEq_sub_eqEq s (le_top : ξ.step a ≤ ⊤) h₁]
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [eqEq_bot_pred_eq_zero] using Pred36.eqEq_sub_eqEq_le_eqEq_sub_eqEq s (bot_le : ⊥ ≤ ξ.step a) h₁
    · simpa only [eqEq_bot_pred_eq_zero] using Pred36.eqEq_sub_eqEq_le_eqEq_sub_eqEq s (bot_le : ⊥ ≤ ξ.step a) h₂

theorem tendsto_eq_gt_eqEq_aux_eqEq : Tendsto (fun A : ℝ≥0 => DefEqEq.eqEq3 s (z.aux11 A) ξ) atTop (𝓝 (DefEqEq.eqEq3 s z ξ)) := by
  simp only [DefEqEq.eqEq3, RFiltration.integralIoi_eq_integral_sub (integrable_sub_eqEq ξ s _)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun A => (integrable_sub_eqEq ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => aux488 ξ s (z.aux_mem_icc_zero A).1 (z.aux_mem_icc_zero A).2 a)
    ((integrable_sub_eqEq ξ s _).abs.add (integrable_sub_eqEq ξ s _).abs) (.of_forall fun a => ?_)
  have lim : ∀ x : Pred36 Λ M, Tendsto (fun A : ℝ≥0 => Pred36.eqEq3 s (z.aux11 A) x) atTop (𝓝 (Pred36.eqEq3 s z x)) := fun x =>
    ((continuous_eq_gt_eqEq2 s x).tendsto z).comp z.tendsto_eq_gt_aux_atTop
  simp only [RFiltration.sub4]
  split_ifs
  exacts [(lim _).sub (lim _), (lim _).sub_const 0]

private theorem aux380 {R : ℝ} (hz : z.Eq5 R) (x y : Pred36 Λ M) (h : y ≤ x) :
    |Pred36.eqEq3 s z x - Pred36.eqEq3 s z y| ≤ R * (val x - val y) := by
  have const : ∀ c (x : Pred36 Λ M), Pred36.eqEq3 s (RFiltration.const c : M.F) x = c * val x := fun c x => by
    rw [← RFiltration.zero_rFiltration_aux_eq, Pred36.eqEq_aux_eq_eqEq_add_mul2, Pred36.eqEq_zero_eq_zero2, zero_add]
  have low := Pred36.eqEq_sub_eqEq_le_eqEq_sub_eqEq s h (z := RFiltration.const (-R)) (z' := z) fun a => by
    rw [RFiltration.const_rFiltration_step_eq_le_top_bot]
    split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have high := Pred36.eqEq_sub_eqEq_le_eqEq_sub_eqEq s h (z := z) (z' := RFiltration.const R) fun a => by
    rw [RFiltration.const_rFiltration_step_eq_le_top_bot]
    split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  rw [const, const] at low high
  rw [abs_le]
  constructor <;> linarith

theorem continuous_eqEq_aux_defEq (A : ℝ≥0) : Continuous (DefEqEq.eqEq3 s (z.aux11 A) : DefEqEq Λ M → ℝ) := by
  refine (LipschitzWith.of_le_add_mul' (A * √(totalOf (Pred36 Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (RFiltration.integralIoi_sub_integralIoi_le A.coe_nonneg
    (sub_le_mul_spread (aux380 s _ (z.aux323 A))) (integrable_sub_eqEq ξ s _) (integrable_sub_eqEq η s _))

end NSAux20
end ProjLine
end CoreLib
