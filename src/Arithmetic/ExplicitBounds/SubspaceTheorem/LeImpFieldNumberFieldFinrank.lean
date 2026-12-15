import Arithmetic.Roth.Subspace.Kappa
import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa9MulMulAdd

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

def LeImpField6 (P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - sumMemSum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (P1 N q d t u : ℝ) * oneAddLog B ≤ J →
    (mulMulAddMul N q t : ℝ) * Real.log (prodMemAbsNorm T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight2 ξ ≤
        J / ((u : ℝ) + 1)

def LeImpFieldNumberFieldFinrank (P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (f3 : InfinitePlace F → Fin q) (f4 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, sumFinMul B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    sumMemSumMulLog T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (sumFinMul B (f3 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (sumFinMul B (f4 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - sumMemSum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (P1 N q d t u : ℝ) * oneAddLog B ≤ J →
    (mulMulAddMul N q t : ℝ) * Real.log (prodMemAbsNorm T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight2 ξ ≤
        J / ((u : ℝ) + 1)

def ImpLeImpImp2 : Prop := ∀ P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, LeImpFieldNumberFieldFinrank P1 → LeImpField6 (kappa30 P1)

def mulAddAddMulMul (P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  mulAddOne11 P1 N q d t u + mulMulAddMul N q (2 * t + 1)

def ImpLeImpImpLeImp : Prop := ∀ P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, LeImpField6 P1 → LeImpField3 (mulAddAddMulMul P1)

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
