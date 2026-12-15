module

public import Arithmetic.CoreLib.Convexity
import Arithmetic.CoreLib.Convexity.DistPowLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace Convexity
variable {X : Type*} [MetricSpace X] [Convexity X]

theorem aux329 (x y : X) (t : ℝ) : ∃ p : X, t ∈ Set.Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  NSDistPowLe.dist_pow_le_one_of_exists_mem x y t
def geodPt (x y : X) (t : ℝ) : X := (aux329 x y t).choose
def mid (x y : X) : X := geodPt x y (1 / 2)
theorem dist_geodPt_pow_le_one_sub_mul (x y z : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist z (geodPt x y t) ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (aux329 x y t).choose_spec ht z
def MemIccZeroOneGeodPt (K : Set X) : Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, geodPt x y t ∈ K
def MemIccZeroOneSub (f : X → ℝ) : Prop :=
  ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, (1 - t) * f x + t * f y ≤ f (geodPt x y t)
structure IsClosedConvex (K : Set X) : Prop where
  closed : IsClosed K
  convex : MemIccZeroOneGeodPt K
  ne : K.Nonempty
def absZeroEq7 (x : ℕ → X) : ℕ → X
  | 0 => x 0
  | n + 1 => geodPt (absZeroEq7 x n) (x (n + 1)) (1 / (n + 2))
def DistEqMul (γ : ℝ≥0 → X) (c : ℝ) : Prop := ∀ s t, dist (γ s) (γ t) = c * |(s:ℝ) - t|
def field5 (γ : ℝ≥0 → X) (n : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)
end Convexity

end CoreLib
