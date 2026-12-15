import Arithmetic.Roth.Subspace.MaxOneISup

section

noncomputable section
namespace Arithmetic2.Roth2.Subspace2
open NumberField

variable {F : Type} [Field F] [NumberField F]

def oneAddLog {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ :=
  1 + Real.log |(discr F : ℝ)| + Real.log (maxOneISup B)

def sumMemSum {N : ℕ} (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) : ℝ :=
  ∑ v ∈ T, (((∑ i, a v i) - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def sumMemSumMulLog {N : ℕ} (T : Finset (FinitePlace F)) (a : FinitePlace F → Fin N → ℕ) : ℝ :=
  ∑ v ∈ T, ((∑ i, a v i : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def LeImpField (P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight2 ξ ≤ J / ((u : ℝ) + 1)

def LeImpField8 (P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → affineHeight2 ξ ≤ J / ((u : ℝ) + 1)

def kappa30 (P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  P1 N q d t u + (u + 1) + 6 * d ^ 2 * N ^ 2

def ImpLeImpImpLeImpKappa30 : Prop := ∀ P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, LeImpField8 P1 → LeImpField (kappa30 P1)

def supLePow {N : ℕ} (r : ℕ) (a : Fin N → ℕ) : ℕ :=
  if Finset.univ.sup a ≤ r ^ 2 then 1 else Finset.univ.sup a / r

def divSupLeDef {N : ℕ} (r : ℕ) (a : Fin N → ℕ) (i : Fin N) : ℕ := a i / supLePow r a

def FinImpLe : Prop :=
  ∀ (N r : ℕ) (a : Fin N → ℕ), 2 ≤ r →
    (∀ i, divSupLeDef r a i ≤ r ^ 2) ∧
    ((∑ i, a i : ℕ) : ℝ) - 1 - ((N : ℝ) + 1) * (∑ i, a i : ℕ) / r ≤
      (supLePow r a : ℝ) * (((∑ i, divSupLeDef r a i : ℕ) : ℝ) - 1) ∧
    1 ≤ supLePow r a ∧ (1 ≤ ∑ i, a i → supLePow r a ≤ ∑ i, a i)

def mulAddOne11 (P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  P1 N q d (2 * t + 1) u + 2 * (t + 1)

def ImpLeImpImpLeImpDef : Prop := ∀ P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, LeImpField P1 → LeImpField3 (mulAddOne11 P1)

def FintypeImpFinImpDimOf : Prop :=
  ∀ (N d r : ℕ) (l s₃ Δ J : ℝ) (ι : Type) [Fintype ι] (a : ι → Fin N → ℕ) (dimOf : ι → ℝ), 2 ≤ r →
    0 ≤ l → 0 ≤ s₃ → 0 < Δ → 0 ≤ J → (∀ P, 0 ≤ dimOf P) → 24 * (N : ℝ) * (N + 1) ≤ Δ * r →
    ∑ P, ((∑ i, a P i : ℕ) : ℝ) * dimOf P ≤ 6 * (d : ℝ) * N * J →
    l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * dimOf P - l * d * Δ * J / 4 - 6 * (d : ℝ) * N * s₃ * J ≤
      ∑ P, max 0 (l * (((∑ i, divSupLeDef r (a P) i : ℕ) : ℝ) - 1) - s₃) * (supLePow r (a P) : ℝ) * dimOf P

end Arithmetic2.Roth2.Subspace2
