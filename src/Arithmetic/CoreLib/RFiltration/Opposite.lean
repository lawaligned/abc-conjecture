module

public import Arithmetic.CoreLib.RFiltration.DenseRFiltrationAbsRange
public import Arithmetic.CoreLib.MetricCone.InnerSubInnerLeNrmMulDist
import Arithmetic.CoreLib.RFiltration.DistRescaleByOneDiv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace RFiltration
variable {L : Type*} [ValLattice L]
theorem convexity2 : Convexity (RFiltration L) := NSAuxAverageEq.convexity2
instance : Convexity (RFiltration L) := convexity2
theorem rescaleBy_one_eq (x : RFiltration L) : rescaleBy 1 x = x := by ext a; simp [rescaleBy_step_eq_zero]
theorem mul_rescaleBy_eq_rescaleBy_mul_rescaleBy (s t : ℝ≥0) (x : RFiltration L) : rescaleBy (s * t) x = rescaleBy s (rescaleBy t x) := NSAuxAverageEq.mul_rescaleBy_eq_rescaleBy_mul_rescaleBy s t x
theorem rescaleBy_zero_eq_const_zero (x : RFiltration L) : rescaleBy 0 x = const 0 := by ext a; simp [rescaleBy_step_eq_zero]
theorem dist_rescaleBy_eq_mul_dist (t : ℝ≥0) (x y : RFiltration L) : dist (rescaleBy t x) (rescaleBy t y) = t * dist x y := NSAuxAverageEq.dist_rescaleBy_eq_mul_dist t x y
theorem dist_rescaleBy_eq_abs_sub_abs_mul (s t : ℝ≥0) (x : RFiltration L) :
    dist (rescaleBy s x) (rescaleBy t x) = |(s:ℝ) - t| * dist x (const 0) := NSAuxAverageEq.dist_rescaleBy_eq_abs_sub_abs_mul s t x
instance : MetricCone (RFiltration L) where
  zero := const 0
  smul := rescaleBy
  one_smul := rescaleBy_one_eq
  mul_smul := mul_rescaleBy_eq_rescaleBy_mul_rescaleBy
  zero_smul' := rescaleBy_zero_eq_const_zero
  distSmulEq := dist_rescaleBy_eq_mul_dist
  geZeroDist := dist_rescaleBy_eq_abs_sub_abs_mul
theorem zero_eq_zero15 : (0 : RFiltration L) = const 0 := rfl
theorem smul_eq11 (t : ℝ≥0) (x : RFiltration L) : t • x = rescaleBy t x := rfl
theorem zero_rFiltration_step_zero (a : ℝ) : (0 : RFiltration L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl
theorem smul_step_step {t : ℝ≥0} (ht : t ≠ 0) (x : RFiltration L) (a : ℝ) : (t • x).step a = x.step (a / t) := ite_eq_right ht
open MetricCone
def Opposite (x x' : RFiltration L) : Prop := x ⊞₂ x' = 0
def Pred37 (x x' : RFiltration L) (S : L) : Prop := inner_ (indic S) x + inner_ (indic S) x' = 0
def Pred64 (x x' z : RFiltration L) : Prop := ∀ a, Pred37 x x' (z.step a)
structure Struct48 {J : Type} (x x' : J → RFiltration L) : Prop where
  opposite2 : ∀ j, Opposite (x j) (x' j)
  pred5 : ∀ i j, Pred64 (x i) (x' i) (x j) ∧ Pred64 (x i) (x' i) (x' j)
end RFiltration

end CoreLib
