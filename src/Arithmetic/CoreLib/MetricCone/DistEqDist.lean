module

public import Arithmetic.CoreLib.MetricCone.NrmEqNrmAnd

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib

namespace MetricCone
variable {X Y : Type*} [MetricSpace X] [MetricCone X] [Convexity X] [MetricSpace Y] [MetricCone Y] [Convexity Y]
open Convexity

theorem inner__mid_eq_inner_ (z x y : X) : inner_ z (mid x y) = inner_ z (x ⊞₂ y) / 2 := by
  rw [mid_eq_one_div, inner__smul_eq_mul_inner_2]; push_cast; ring

theorem nrm_mid_pow_eq (x y : X) : nrm (mid x y) ^ 2 = (nrm x ^ 2 + nrm y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [mid_eq_one_div, nrm_smul_eq_mul_nrm, mul_pow, nrm_pow_eq_nrm_pow_add_nrm, dist_pow_eq_pow_add]; push_cast; ring

theorem dist_eq_dist2 {z x y : X} (e : inner_ z (x ⊞₂ y) = inner_ z x + inner_ z y) : dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have fn230 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have cn : dist z (geodPt x y (1 / 2)) ^ 2 =
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    rw [← mid, dist_pow_eq_pow_add z, inner__mid_eq_inner_, nrm_mid_pow_eq, e, dist_pow_eq_pow_add z x, dist_pow_eq_pow_add z y]; ring
  have flat := dist_geodPt_pow_eq_pow_mul_dist (by norm_num) cn fn230 fn230
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [eq70 x, eq70 y, box, box, dist_smul_eq_mul_dist, mul_pow, mid, mid, flat]
  push_cast; ring

end MetricCone

end CoreLib
