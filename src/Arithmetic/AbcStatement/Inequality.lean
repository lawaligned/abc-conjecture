import Arithmetic.AbcStatement.Tower

section

namespace AbcStatement2

def AbcInequality2 : Prop := ∀ n : ℕ, NaturalInequalityAt2 (1 / (n + 1)) (tower2 3 (12 * n + 90) : ℕ)

def AbcTripleLog : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  78 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (naturalRadical2 (a * b * c)) ≤ 12 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 78)

def PredOneDivAddOne : Prop := ∀ d t : ℕ, Pred7 d (1 / (t + 1)) (tower2 2 (2500 * 2 ^ d * (t + 2)) : ℕ)

end AbcStatement2
