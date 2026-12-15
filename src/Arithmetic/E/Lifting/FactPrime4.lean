import Arithmetic.E.Lifting.Lifts

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib MetricCone

namespace FactPrimeNeZeroModPSystemDist

variable {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X]

theorem mul_dist_one_div (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * nrm x ^ 2 - nrm y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [dist_pow_eq_pow_add, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_, hc, inner_]
  ring

theorem dist_one_div_ge_zero_smul_le (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ nrm x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ nrm x - nrm y / 2 + e ^ 2 / c := by
  have h4 := mul_dist_one_div x y
  have hr : nrm y ≤ nrm x + dist y x := by
    have := dist_triangle y x 0
    unfold nrm
    linarith
  have h6 : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have h8 : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * nrm x - nrm y := by linarith
  have h9 : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h6 hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (nrm x - nrm y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * nrm x - nrm y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA h8]
    nlinarith [sq_nonneg (nrm x - nrm y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end FactPrimeNeZeroModPSystemDist

theorem factPrime64 : FactPrimeNeZeroModPSystemDist := fun x y e c hd hc hx => by
  have := FactPrimeNeZeroModPSystemDist.dist_one_div_ge_zero_smul_le x y e c hd hc hx
  linarith

end Arithmetic2.E.Lifting
