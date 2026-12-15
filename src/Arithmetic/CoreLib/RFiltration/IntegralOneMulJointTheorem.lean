module

public import Arithmetic.CoreLib.RFiltration.RealIciEqStep
import Arithmetic.CoreLib.RFiltration.IntegralOneIndicAddIntegralOne
import Arithmetic.CoreLib.NSAbsSubAbs.MeasurableEqGtRel

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace RFiltration
variable {L : Type*} [ValLattice L]
def integralOneMulJointTheorem (x y : RFiltration L) : ℝ := ∫ p, p.1 * p.2 ∂joint x y
theorem sqrtMul_pow_eq_integral_one_sub_pow (x y : RFiltration L) : sqrtMulIntegral x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂joint x y := NSAbsSubAbs.sqrtMul_pow_eq_integral_one_sub_pow x y
theorem integrable_eq_gt_rel2 (x y : RFiltration L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a => ModularVal.rel (x.step a) (y.step (a - r)) := NSAbsSubAbs.integrable_eq_gt_rel2 x y r
theorem eq_sub (x y : RFiltration L) (r : ℝ) (hr : 0 ≤ r) : fn87 x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂joint x y :=
  NSAbsSubAbs.eq_sub x y r
theorem integrableOn_ioi_zero3 (x y : RFiltration L) : IntegrableOn (fn87 x y) (Set.Ioi 0) := NSAbsSubAbs.integrableOn_ioi_zero3 x y
theorem aux_step_mem {S : Sublattice L} {x y : RFiltration L} (hx : (Set.range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (aux16 x y).step c ∈ S := NSFilterEqGt.aux_step_mem hx hxS hyS c
theorem aux_eq_aux2 (x y : RFiltration L) : aux16 x y = aux16 y x := NSFilterEqGt.aux_eq_aux2 x y
theorem integralIoi_add_integralIoi_le_integralIoi_aux (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : RFiltration L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integralIoiZeroStepAdd deg x + integralIoiZeroStepAdd deg y ≤ integralIoiZeroStepAdd deg (aux16 x y) :=
  NSFilterEqGt.integralIoi_add_integralIoi_le_integralIoi_aux deg S h0 sup hx hy hxS hyS
theorem joint_comp_eq_joint_map_eq_gt (φ ψ : ℝ → ℝ) (hφ : Struct34 φ) (hψ : Struct34 ψ) (x y : RFiltration L) :
    joint (comp φ hφ x) (comp ψ hψ y) = (joint x y).map fun p => (φ p.1, ψ p.2) := NSFilterEqGt.joint_comp_eq_joint_map_eq_gt φ ψ hφ hψ x y
theorem joint_eq_map_eq_gt (x : RFiltration L) : joint x x = x.lawOn.map fun a => (a, a) := NSFilterEqGt.joint_eq_map_eq_gt x
theorem joint_rescaleBy_eq_joint_map_eq_gt (s t : ℝ≥0) (x y : RFiltration L) :
    joint (rescaleBy s x) (rescaleBy t y) = (joint x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  NSFilterEqGt.joint_rescaleBy_eq_joint_map_eq_gt s t x y
theorem joint_aux_eq_joint_eq_gt (x y : RFiltration L) : joint x (aux16 x y) = (joint x y).map fun p => (p.1, p.1 + p.2) := NSFilterEqGt.joint_aux_eq_joint_eq_gt x y
theorem aux_lawOn_eq_joint_map_eq_gt (x y : RFiltration L) : (aux16 x y).lawOn = (joint x y).map fun p => p.1 + p.2 := NSFilterEqGt.aux_lawOn_eq_joint_map_eq_gt x y
theorem integralOne_add_integralOne_le (z : RFiltration L) {x y : RFiltration L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integralOneMulJointTheorem z x + integralOneMulJointTheorem z y ≤ integralOneMulJointTheorem z (aux16 x y) := NSFilterEqGt.integralOne_add_integralOne_le_integralOne_aux z hx hy
end RFiltration

end CoreLib
