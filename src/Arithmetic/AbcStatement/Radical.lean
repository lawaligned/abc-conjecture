import Arithmetic.CoreLib.Defs

section

namespace AbcStatement2

open NumberField Height IsDedekindDomain Real Module

def naturalRadical2 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt2 (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical2 (a * b * c) : ℝ) ^ (1 + ε)

def GtZeroExistsNaturalInequalityAt2Def : Prop := ∀ ε > 0, ∃ K, NaturalInequalityAt2 ε K

def ExistsImpComputable : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NaturalInequalityAt2 (1 / (n + 1)) (K n)

variable {F : Type} [Field F] [NumberField F]

noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def Pred7 (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + log |(discr F : ℝ)|)

def ExistsPredDef (ε : ℝ) : Prop := ∀ d, ∃ A, Pred7 d ε A

def Uniform : Prop := ∀ ε > 0, ExistsPredDef ε

def ExistsImpComputable₂AndPred : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, Pred7 d (1 / (n + 1)) (A d n)

def ExistsImpComputableAndPred : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, Pred7 d ε (A d)

end AbcStatement2
