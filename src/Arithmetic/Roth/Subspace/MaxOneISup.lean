import Arithmetic.Roth.Subspace.FiniteNorm

section

noncomputable section
namespace Arithmetic2.Roth2.Subspace2
open NumberField

variable {F : Type} [Field F] [NumberField F]

def maxOneISup {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  max 1 (⨆ f : Fin q, ⨆ i : Fin N, ⨆ j : Fin N, house ((B f i j : 𝓞 F) : F))

def sumFinMul {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i : Fin N) (x : Fin N → F) : F :=
  ∑ j : Fin N, ((B f i j : 𝓞 F) : F) * x j

def oneAddLog3 {q N : ℕ} (T : Finset (FinitePlace F)) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (prodMemAbsNorm T) + Real.log (maxOneISup B)

def LeImpField3 (P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (f3 : InfinitePlace F → Fin q) (f4 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (sumFinMul B (f3 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (sumFinMul B (f4 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (P1 N q d t u : ℝ) * oneAddLog3 T B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight2 ξ ≤ J / ((u : ℝ) + 1)

def oneAddLog2 {N : ℕ} (B : Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (maxOneISup fun _ : Fin 1 => B)

def LeImpField5 (P1 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N D t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = D → ∀ (σ : F →+* ℂ)
    (B : Matrix (Fin N) (Fin N) (𝓞 F)), B.det ≠ 0 →
  ∀ (y : Fin (N - 1) → Fin N → ℤ), LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
  ∀ (c : Fin N → ℝ) (J : ℝ), (∀ i, c i ≤ 1) → ∑ i, c i ≤ -(1 / ((t : ℝ) + 1)) →
    (∀ i b, ‖σ (sumFinMul (fun _ : Fin 1 => B) 0 i fun j => (y b j : F))‖ ≤ Real.exp (c i * J)) →
    (P1 N D t u : ℝ) * oneAddLog2 B ≤ J →
    ∃ ξ : Fin N → ℤ, ξ ≠ 0 ∧ (∀ b, ξ ⬝ᵥ y b = 0) ∧ Real.log (iSupFinAbs ξ) ≤ J / ((u : ℝ) + 1)

end Arithmetic2.Roth2.Subspace2
