module

public import Arithmetic.CoreLib.Convexity.DistZeroPow

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace CoreLib
namespace Convexity
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [Convexity X]

theorem memIcc_eq_gt_distZero (γ : ℝ≥0 → X) (s : ℝ≥0) : MemIccZeroOneSub fun n => distZeroPow γ n s := by
  intro x y t ht
  have cn := dist_geodPt_pow_le_one_sub_mul x y (γ s) ht
  have drop : 0 ≤ t * (1 - t) * dist x y ^ 2 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  simp only [distZeroPow, ← mul_div_assoc, ← add_div, dist_comm _ (γ s)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem DistEqMul.memIcc_field (h : DistEqMul γ c) : MemIccZeroOneSub (field5 γ) := fun x y t ht =>
  le_of_tendsto_of_tendsto' (((h.tendsto_distZero_atTop_field x).const_mul _).add ((h.tendsto_distZero_atTop_field y).const_mul _))
    (h.tendsto_distZero_atTop_field _) fun s => memIcc_eq_gt_distZero γ s x y t ht

end Convexity
end CoreLib
