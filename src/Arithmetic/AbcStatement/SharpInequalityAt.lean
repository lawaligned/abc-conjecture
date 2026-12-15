import Arithmetic.AbcStatement.Radical

section

namespace AbcStatement2

open NumberField Real Module

def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C

def GtZeroExistsSharpInequalityAtDef : Prop := ∀ ε > 0, ∀ d, ∃ C, SharpInequalityAt d ε C

def ExistsImpComputable₂ : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (C d n)

end AbcStatement2
