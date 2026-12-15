import Arithmetic.ExplicitBounds.SubspaceTheorem.AbsInlEqGtSub
import Arithmetic.NSFactPrimeField.FinPowAddOneNamespace
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Arithmetic2

def kappa3 (d : ℕ) : ℕ := 16 * (d + 1) ^ 2

def kappa3MulOne (F : Type) [Field F] [NumberField F] (d : ℕ) : ℝ :=
  (kappa3 d : ℝ) * (1 + Real.log |(discr F : ℝ)|)

def fn28 {R : Type} [CommRing R] {N : ℕ} (y : Fin (N - 1) → Fin N → R) (j : Fin N) : R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (oneLtOne j i))

def FieldNumberFieldFinrank8 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : InfinitePlace F → ℝ, (∀ w, 0 ≤ x w) → ∃ θ : 𝓞 F, ∀ w : InfinitePlace F, |w (θ :
      F) - x w| ≤ Real.exp (kappa3MulOne F d)

def FieldNumberFieldFinrank18 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : F, ∃ β : 𝓞 F, ∀ w : InfinitePlace F, w (x - (β : F)) ≤ Real.exp (kappa3MulOne F d)

def FieldNumberFieldFinrank7 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ U : Ideal (𝓞 F), U ≠ ⊥ → ∃ u ∈ U, u ≠ 0 ∧
    ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (kappa3MulOne F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)

def FieldNumberFieldFinrank3 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : ι → 𝓞 F) (x : ℤ), (∀ g, V g ≠ 0) → x ≠ 0 →
    (∀ v : FinitePlace F, ∃ g, v ((x : 𝓞 F) : F) ≤ v ((∏ g' ∈ Finset.univ.erase g, V g' : 𝓞 F) :
        F)) →
    ∃ A : ι → 𝓞 F, ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, V g' = (x : 𝓞 F) ∧
      ∀ g, NSFactPrimeField.logMaxOne (A g) ≤ ((d : ℝ) + 2) * ∑ g', NSFactPrimeField.logMaxOne (V g') + Arithmetic2.logPlus x + ((Fintype.card ι : ℝ) +
          1) * kappa3MulOne F d

def FieldLeImp : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F], 2 ≤ N → ∀ y : Fin (N - 1) → Fin N → F, LinearIndependent F y →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ y b = 0) → ∃ μ : F, μ ≠ 0 ∧ ∀ j, fn28 y j = μ * ξ j

def FieldNumberFieldLe2 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → ∀ ξ : Fin N → F, ξ ≠ 0 →
    ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ ξ j₁ ≠ 0 ∧ affineHeight2 ξ ≤ ((N : ℝ) - 1) * affineHeight2 (![ξ j₁, ξ j₂] : Fin 2 → F)

def FieldNumberFieldFinrank32 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ ξ₁ ξ₂ : 𝓞 F, ξ₁ ≠ 0 →
    ∃ (a cc g s₀ t₀ : 𝓞 F) (M₀ : ℤ) (n2 : ℕ), n2 ≤ d ∧ M₀ ≠ 0 ∧ Arithmetic2.logPlus M₀ ≤ kappa3MulOne F d ∧
      (M₀ : 𝓞 F) * ξ₁ = g * a ∧ (M₀ : 𝓞 F) * (ξ₂ + (n2 : 𝓞 F) * ξ₁) = g * cc ∧
      s₀ * a + t₀ * cc = (M₀ : 𝓞 F) ∧ cc ≠ 0 ∧
      (∀ x ∈ [a, cc, s₀, t₀], NSFactPrimeField.logMaxOne x ≤ affineHeight2 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + kappa3MulOne F d) ∧
      NSFactPrimeField.logMaxOne g ≤ max (NSFactPrimeField.logMaxOne ξ₁) (NSFactPrimeField.logMaxOne ξ₂) + kappa3MulOne F d ∧
      (d : ℝ) * affineHeight2 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) - kappa3MulOne F d ≤ Real.log |(Algebra.norm ℤ cc
          : ℝ)|

def FieldNumberFieldFinrank29 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ x : 𝓞 F,
    Arithmetic2.logPlus (Algebra.norm ℤ x) ≤ (d : ℝ) * NSFactPrimeField.logMaxOne x ∧
    (x ≠ 0 → ∀ w : InfinitePlace F, -(((d : ℝ) - 1) * NSFactPrimeField.logMaxOne x) ≤ Real.log (w (x : F)))

end ExplicitBounds2.SubspaceTheorem2
