import Arithmetic.Roth.Subspace.Kappa3

section

noncomputable section
namespace Arithmetic2.Roth2.Subspace2
open NumberField

def FieldNumberFieldFin8 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K) (x : Fin n → K), 0 ≤ sumFinitePlaceMin L x

def FieldNumberFieldFin4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n ≤ q → FinImpFinInjectiveImp L →
    ∀ j, L j ≠ 0

def FieldNumberFieldFin5 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n < q → FinImpFinInjectiveImp L →
    ∀ x : Fin n → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) →
    ∃ (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin q) (f4 : FinitePlace K → Fin n → Fin q),
      Frames2 L T f3 f4 ∧
      (q : ℝ) * affineHeight2 x ≤ sumInfinitePlaceSum L T f3 f4 x + sumFinitePlaceMin L x -
        (n.choose 2 : ℝ) * (Real.log (prodMemAbsNorm T) / (Module.finrank ℚ K : ℝ)) + C n q * oneAddListHeight2_2 L

def maxMulAdd (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (n q d t : ℕ) : ℕ :=
  max (A n q d (2 * t + 1)) (2 * (t + 1) * C n q + 1)

end Arithmetic2.Roth2.Subspace2
