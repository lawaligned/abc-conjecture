import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicNorm

section

noncomputable section
namespace ExplicitBounds2.NSFieldCharZero2

def elimAbsEq (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

end ExplicitBounds2.NSFieldCharZero2
