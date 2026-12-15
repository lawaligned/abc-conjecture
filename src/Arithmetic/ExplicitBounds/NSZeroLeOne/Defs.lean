import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

section

noncomputable section

namespace ExplicitBounds2.NSZeroLeOne

open NumberField

def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def fn36 {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def mulDivOne {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2

def mul4 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3

def addOneMulAdd (d r : ℕ) : ℕ := 100 * (mul4 d + (d + 1) * r ^ 4)

end ExplicitBounds2.NSZeroLeOne
