module

public import Arithmetic.CoreLib.ProjLine.ContinuousEqEqAuxDefEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity ModularVal
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace NSAux20

theorem le146 {F G : DefEqEq Λ M → DefEqEq Λ M → ℝ} (hF : Continuous fun p : DefEqEq Λ M × DefEqEq Λ M => F p.1 p.2)
    (hG : Continuous fun p : DefEqEq Λ M × DefEqEq Λ M => G p.1 p.2)
    (h : ∀ f (c c' : Struct21 M), F (c.projLineCoreLib Λ f) (c'.projLineCoreLib Λ f) ≤ G (c.projLineCoreLib Λ f) (c'.projLineCoreLib Λ f)) (ξ η : DefEqEq Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', imp2, distFrobIterInv⟩ := DefEqEq.and14 ξ η (half_pos hε) 0
  exact ⟨(c.projLineCoreLib Λ f, c'.projLineCoreLib Λ f), h f c c', (max_le imp2 distFrobIterInv).trans_lt (half_lt_self hε)⟩

theorem le74 {F G : DefEqEq Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : Struct21 M), F (c.projLineCoreLib Λ f) ≤ G (c.projLineCoreLib Λ f)) (ξ : DefEqEq Λ M) : F ξ ≤ G ξ :=
  le146 (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : DefEqEq Λ M) (s : OnePoint K) (z z' : M.F)

theorem eqEq_zero_eq_zero4 : DefEqEq.eqEq3 s (0 : M.F) ξ = 0 := by simp [DefEqEq.eqEq3, RFiltration.integralIoiZeroStepAdd, Pred36.eqEq_zero_eq_zero2]

theorem eqEq_sub_eqEq_le_nrm_mul_dist : DefEqEq.eqEq3 s z ξ - DefEqEq.eqEq3 s z η ≤ nrm z * dist ξ η := by
  have clip : ∀ A : ℝ≥0, DefEqEq.eqEq3 s (z.aux11 A) ξ - DefEqEq.eqEq3 s (z.aux11 A) η ≤ dist (z.aux11 A) 0 * dist ξ η := fun A =>
    le146 (F := fun ξ η => DefEqEq.eqEq3 s (z.aux11 A) ξ - DefEqEq.eqEq3 s (z.aux11 A) η)
      (G := fun ξ η => dist (z.aux11 A) 0 * dist ξ η)
      (((continuous_eqEq_aux_defEq s z A).comp continuous_fst).sub ((continuous_eqEq_aux_defEq s z A).comp continuous_snd))
      (continuous_dist.const_mul _)
      (fun f c c' => by simpa only [eqEq_zero_eq_zero4, sub_zero] using eqEq_projLine_sub_eqEq_projLine_sub_eqEq c c' f s (z.aux11 A) 0) ξ η
  exact le_of_tendsto_of_tendsto' ((tendsto_eq_gt_eqEq_aux_eqEq ξ s z).sub (tendsto_eq_gt_eqEq_aux_eqEq η s z))
    ((z.tendsto_eq_gt_aux_atTop.dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuous_eqEq : Continuous (DefEqEq.eqEq3 s z : DefEqEq Λ M → ℝ) :=
  (LipschitzWith.of_le_add_mul' (nrm z) fun ξ η => sub_le_iff_le_add'.1 (eqEq_sub_eqEq_le_nrm_mul_dist ξ η s z)).continuous

theorem continuous_eq_gt3 : Continuous fun ξ : DefEqEq Λ M => ξ.eq20 s :=
  (LipschitzWith.mk_one fun ξ η => DefEqEq.dist2 ξ η s).continuous

end NSAux20
end ProjLine
end CoreLib
