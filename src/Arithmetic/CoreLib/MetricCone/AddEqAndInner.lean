module

public import Arithmetic.CoreLib.MetricCone.InnerSubInnerLeNrmMulDist
public import Arithmetic.CoreLib.GeodPtEqDivZeroEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace MetricCone
theorem add_eq_and_inner_ {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X] [MetricCone X]
    [Convexity X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C) (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E} (fn94 : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ inner_ (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v := by
  have hz : (0 : E) ∈ C := by simpa using hC 0 v fn94
  have hn : ∀ u ∈ C, nrm (f u) = ‖u‖ := fun u hu => by rw [nrm, ← h0, hf u hu 0 hz, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, inner_ (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [inner_, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v fn94 w hw
  have hb : nrm (f v ⊞₂ f w) ^ 2 = ‖v + w‖ ^ 2 := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, hn v fn94, hn w hw, hi v fn94 w hw, norm_add_sq_real]; ring
  refine ⟨eq298 (le_of_sq_le_sq (by rw [hb, hn _ hvw]) (zero_le_nrm _)) (le_of_eq ?_), hi v fn94 w hw, fun a => ?_⟩
  · rw [hb, hi _ hvw v fn94, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · refine eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [dist_pow_eq_pow_add, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, hn _ (hC a v fn94), hn v fn94, hi _ (hC a v fn94) v fn94, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg a.coe_nonneg]
    ring
end MetricCone

end CoreLib
