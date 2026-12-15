module

public import Arithmetic.CoreLib.Convexity.IsClosedConvex

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

class MetricCone (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  distSmulEq : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y
  geZeroDist : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * dist x 0

namespace MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X]
def nrm (x : X) : ℝ := dist x 0
def inner_ (x y : X) : ℝ := (nrm x ^ 2 + nrm y ^ 2 - dist x y ^ 2) / 2
variable [Convexity X]
def box (x y : X) : X := (2 : ℝ≥0) • Convexity.mid x y
scoped infixl:65 " ⊞₂ " => box
structure ZeroMemSmulGeZero (K : Set X) : Prop where
  zero : (0 : X) ∈ K
  smul : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
  add : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, inner_ z (x ⊞₂ y) = inner_ z x + inner_ z y
def Struct39 (n n' z : X) : Prop := inner_ z n + inner_ z n' = 0
def aux14 (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => aux14 x n ⊞₂ x n
end MetricCone

end CoreLib
