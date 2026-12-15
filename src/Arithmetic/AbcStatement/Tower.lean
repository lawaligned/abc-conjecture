import Arithmetic.AbcStatement.Radical

section

namespace AbcStatement2

def tower2 : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower2 h x

def NaturalInequalityAt2OneDiv : Prop := ∀ n : ℕ, NaturalInequalityAt2 (1 / (n + 1)) (tower2 10 (2 ^ 15 * (n + 2)) : ℕ)

def PredOneDiv : Prop := ∀ d n : ℕ, Pred7 d (1 / (n + 1)) (tower2 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end AbcStatement2
