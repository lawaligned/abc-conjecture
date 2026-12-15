module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

class ModularVal (L : Type*) [Lattice L] where
  val : L → ℝ
  modular : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  strict : StrictMono val
  up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
export ModularVal (val)

namespace ModularVal
variable {L : Type*} [Lattice L] [ModularVal L]
def rel (a b : L) : ℝ := val a - val (a ⊓ b)
def spread (a b : L) : ℝ := val (a ⊔ b) - val (a ⊓ b)
end ModularVal

class ValLattice (L : Type*) extends CompleteLattice L, ModularVal L where
  val_bot : val (⊥ : L) = 0
def totalOf (L : Type*) [ValLattice L] : ℝ := val (⊤ : L)

class ShiftLattice (L : Type*) [Lattice L] extends ModularVal L where
  rank : ℝ
  shift : ℝ → L ≃o L
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  shiftEqAdd : ∀ s a, val (shift s a) = val a + s * rank
  base : L
  field102 : val base = 0
  zeroLeImpBaseLe : ∀ s, 0 ≤ s → base ≤ shift s base

end CoreLib
