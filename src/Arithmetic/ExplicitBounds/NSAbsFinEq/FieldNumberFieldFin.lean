import Arithmetic.AbcStatement.Pair.EqAdjoinInsertEq

section

namespace ExplicitBounds2.NS256.NSAbsFinEq

open NumberField Height MvPolynomial Module

def FieldNumberFieldPolynomial : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (α : F), p ≠ 0 → p.eval α = 0 →
    logHeight₁ α ≤ logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) + finrank ℚ F * Real.log 2

def FieldNumberFieldFin10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    logHeight y ≤ ∑ i, logHeight₁ (y i)

end ExplicitBounds2.NS256.NSAbsFinEq
