import Arithmetic.AbcStatement.Radical

noncomputable section
namespace Arithmetic2.PlaneModel2
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev AlgebraicNumbers2 := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers2 Ω]

def Place2 := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : AlgebraicNumbers2, a ≠ 0 → v (algebraMap AlgebraicNumbers2 Ω a) = 1}

def Genus2 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Place2 Ω →₀ ℤ, N ≤ D.degree →
  (finrank AlgebraicNumbers2 (Submodule.span AlgebraicNumbers2 {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1
end

def HasLargeHeight2 (G : MvPolynomial (Fin 2) AlgebraicNumbers2) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers2 Ω) (x y : Ω) (g : ℕ),
    Transcendental AlgebraicNumbers2 x ∧ AlgebraicNumbers2⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus2 Ω g

def ExplicitConstantsForm : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers2) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), finrank ℚ K = d → G.totalDegree ≤ δ → HasLargeHeight2 (map i G) → (∀ m, AbcStatement2.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, eval P G = 0 → ∀ j, AbcStatement2.ht (P j) ≤
      (15 * δ * d : ℝ) ^ (2 * 10 ^ 14 * d ^ 3) * (H + Real.log |(discr K : ℝ)| + 1) + (15 * δ * d : ℝ) ^ (2 * 10 ^ 39 * d ^ 3)

end Arithmetic2.PlaneModel2
