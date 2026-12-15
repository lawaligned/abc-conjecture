module

public import Arithmetic.CoreLib.RFiltration.IntegralOneMulJointTheorem
import Arithmetic.CoreLib.NSAbsSubAbs.RangeAuxZeroAux
import Arithmetic.CoreLib.NSAbsSubAbs.TendstoEqGtSqrtMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace RFiltration
variable {L : Type*} [ValLattice L]
theorem sqrtMul_eq_zero2 (x : RFiltration L) : sqrtMulIntegral x x = 0 := NSAbsSubAbs.sqrtMul_eq_zero2 x
theorem sqrtMul_eq_sqrtMul2 (x y : RFiltration L) : sqrtMulIntegral x y = sqrtMulIntegral y x := by simp only [sqrtMulIntegral, add_comm]
theorem sqrtMul_le_sqrtMul_add_sqrtMul2 (x y z : RFiltration L) : sqrtMulIntegral x z ≤ sqrtMulIntegral x y + sqrtMulIntegral y z := NSAbsSubAbs.sqrtMul_le_sqrtMul_add_sqrtMul2 x y z
theorem eq446 {x y : RFiltration L} (h : sqrtMulIntegral x y = 0) : x = y := NSAbsSubAbs.eq446 h
instance : MetricSpace (RFiltration L) where
  dist := sqrtMulIntegral
  dist_self := sqrtMul_eq_zero2
  dist_comm := sqrtMul_eq_sqrtMul2
  dist_triangle := sqrtMul_le_sqrtMul_add_sqrtMul2
  eq_of_dist_eq_zero := eq446
theorem dist_eq_sqrt_mul_integral_ioi_zero (x y : RFiltration L) : dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (fn87 x y r + fn87 y x r)) := rfl
theorem dist_pow_eq_integral_pow (x y : RFiltration L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂joint x y := sqrtMul_pow_eq_integral_one_sub_pow x y
theorem spread_step_integral (x y : RFiltration L) : Integrable (fun a => ModularVal.spread (x.step a) (y.step a)) ∧
    ∫ a, ModularVal.spread (x.step a) (y.step a) ≤ √(totalOf L) * dist x y :=
  ⟨NSAbsSubAbs.integrable_eq_gt_spread x y, NSAbsSubAbs.spread_step_integral x y⟩
theorem range_step_finite_and_step_eq_top (x : RFiltration L) {ε : ℝ} (hε : 0 < ε) : ∃ y : RFiltration L, (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε := NSAbsSubAbs.range_step_finite_and_step_eq_top x hε
theorem dense_rFiltration_abs_range2 : Dense {x : RFiltration L | (Set.range x.step).Finite} := fun x =>
  Metric.mem_closure_iff.2 fun _ hε => (range_step_finite_and_step_eq_top x hε).imp fun _ h => ⟨h.1, h.2.2⟩
theorem completeSpace2 : CompleteSpace (RFiltration L) :=
  Metric.complete_of_convergent_controlled_sequences ((1 / 2) ^ ·) (fun _ => by positivity) fun u hu =>
    (NSAbsSubAbs.tendsto_eq_gt_sqrtMul u hu).imp fun _ => tendsto_iff_dist_tendsto_zero.2
theorem strictMono_and_tendsto_eq_gt_spread_step {x : ℕ → RFiltration L} {y : RFiltration L} (h : Tendsto x atTop (𝓝 y)) : ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => ModularVal.spread ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  NSAbsSubAbs.strictMono_and_tendsto_eq_gt_spread_step (tendsto_iff_dist_tendsto_zero.1 h)
end RFiltration

end CoreLib
