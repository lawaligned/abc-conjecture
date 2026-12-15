module

public import Arithmetic.CoreLib.Convexity.GeodPtEqGeodPt
import Arithmetic.CoreLib.Convexity.MemIccZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace Convexity
variable {X : Type*} [MetricSpace X] [Convexity X]

theorem and_of_exists (K : Set X) (x : X) : ∃ p : X, IsClosedConvex K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := NSMemIccZero.and_of_exists K x
def proj (K : Set X) (x : X) : X := (and_of_exists K x).choose
theorem sum_of_exists {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := NSMemIccZero.sum_of_exists s w x
def structureEqMemDecidableEq {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : X :=
  (sum_of_exists s w x).choose
structure EqMem {r : Type} [DecidableEq r] (K : Finset r → Set X) : Prop where
  cc : ∀ S, IsClosedConvex (K S)
  inter : ∀ S T, K S ∩ K T = K (S ∩ T)
  proj_mem : ∀ S T, ∀ y ∈ K T, proj (K S) y ∈ K (S ∩ T)
end Convexity

end CoreLib
