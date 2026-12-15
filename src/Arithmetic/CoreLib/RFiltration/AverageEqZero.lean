module

public import Arithmetic.CoreLib.RFiltration.InnerConstEqMul

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
open MetricCone Convexity
variable {L : Type*} [ValLattice L] (hm : totalOf L = 1)
include hm

theorem average_eq_zero5 (x : RFiltration L) : x.average2.average = 0 := by rw [average2, aux_average_eq_average, hm]; ring

theorem aux_average_eq_average2 (x : RFiltration L) (c : ℝ) : (x.aux30 c).average2 = x.average2 := by
  rw [average2, average2, aux_eq_aux_add, aux_average_eq_average, hm]; congr 1; ring

theorem average_eq_average2 (x : RFiltration L) : x.average2.average2 = x.average2 := aux_average_eq_average2 hm x _

theorem const_rFiltration_average_eq (c : ℝ) : (const c : RFiltration L).average2 = 0 := by
  rw [← zero_rFiltration_aux_eq, aux_average_eq_average2 hm, average2, zero_average_eq_zero, neg_zero, aux_zero_eq2]

theorem inner__average_eq_inner_ (x y : RFiltration L) : inner_ x.average2 y.average2 = inner_ x y - x.average * y.average := by
  rw [show y.average2 = y.aux30 (-y.average) from rfl, inner__aux_eq_inner__add_mul_average, average_eq_zero5 hm, average2, inner__aux_eq_inner_]; ring

theorem nrm_average_pow_eq (x : RFiltration L) : nrm x.average2 ^ 2 = nrm x ^ 2 - x.average ^ 2 := by
  rw [← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, inner__average_eq_inner_ hm, sq]

theorem dist_pow_eq_dist_average_pow_add (x y : RFiltration L) : dist x y ^ 2 = dist x.average2 y.average2 ^ 2 + (x.average - y.average) ^ 2 := by
  rw [dist_pow_eq_pow_add, dist_pow_eq_pow_add, nrm_average_pow_eq hm, nrm_average_pow_eq hm, inner__average_eq_inner_ hm]; ring

theorem dist_average_le_dist_average (x y : RFiltration L) : dist x.average2 y.average2 ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_pow_eq_dist_average_pow_add hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem nrm_average_le_dist (x : RFiltration L) (c : ℝ) : nrm x.average2 ≤ dist x (const c) := by
  have := dist_average_le_dist_average hm x (const c)
  rwa [const_rFiltration_average_eq hm] at this

theorem nrm_average_le (x : RFiltration L) : nrm x.average2 ≤ nrm x := nrm_average_le_dist hm x 0

theorem dist_const_pow_eq (x : RFiltration L) (c : ℝ) : dist x (const c) ^ 2 = nrm x.average2 ^ 2 + (x.average - c) ^ 2 := by
  rw [dist_pow_eq_dist_average_pow_add hm, const_rFiltration_average_eq hm, eq163, hm, mul_one, nrm]

theorem nrm_mid_average_pow (x y : RFiltration L) :
    nrm (mid x y).average2 ^ 2 ≤ (nrm x.average2 ^ 2 + nrm y.average2 ^ 2) / 2 - dist x.average2 y.average2 ^ 2 / 4 := by
  have cn := dist_geodPt_pow_le_one_sub_mul x y (const ((x.average + y.average) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, dist_const_pow_eq hm, dist_const_pow_eq hm, dist_const_pow_eq hm,
    dist_pow_eq_dist_average_pow_add hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((geodPt x y (1 / 2)).average - (x.average + y.average) / 2)]

end RFiltration
end CoreLib
