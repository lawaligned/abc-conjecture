import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa9MulMulAdd
import Arithmetic.ExplicitBounds.SubspaceTheorem.LeImpFieldNumberFieldFinrank
import Arithmetic.ExplicitBounds.SubspaceTheorem.AbsInlKappa13KappaMul

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial _root_.NumberField Arithmetic2

def fieldKappaMulMulAdd (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q)
    (M M₀ : ℤ) (f3 : ℕ) (j₁ j₂ : Fin N) : FinSubOne N q d → MvPolynomial (FinSubOneFinSub N q d) R :=
  absInlEq29 R B arg47 M M₀ f3 j₁ j₂ (field25 N q d t) (mulAddSubMulAdd N q t) (kappa9MulMulAdd N q t) (mulAddOne8 N q t)

def nullEqFin4 (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (m k : ℕ)
    (ρ : FinSubOne N q d → MvPolynomial (FinSubOneFinSub N q d) R) (τ : FinSubOneFinSub N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => m) :=
  null (ι := FinSubOneFinSub N q d × Fin d) (κ := FinSubOne N q d × Fin d) (φ := Unit) p (ModP.Fbar p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => genPt p (fun _ : FinSubOneFinSub N q d × Fin d => m) (ModP.Fbar p) (l, x.2)) (ρ x.1))
          (fun x => τ x.1) γ
    (fun j _ => (∏ i, inclOf p _ _ (X (absZeroEq19 j, i))) ^ g j)

def LeImpOne4 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], addMulAddAddMulAddAdd N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (f3 : ℕ) (j₁ j₂ : Fin N),
    f3 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    inclOf p _ (ModP.Fbar p)
            (∏ i, X (FinSubOneFinSub.fn235, i) ^ mulMulAddAdd N q d t * X (FinSubOneFinSub.g, i) ^ addMulMulAddDef N q d t * X (FinSubOneFinSub.fn145, i) ^ ex i) ∈
      nullEqFin4 p N q d σ (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
        (fieldKappaMulMulAdd N q d t R B arg47 M M₀ f3 j₁ j₂) (absInlEq12 N q d t c h') (absZeroEq24 N q d t u h')
            (absZeroEq13 N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def normMulNorm2 {N q d : ℕ} (z : FinSubOneFinSub N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z FinSubOneFinSub.fn235) * Algebra.norm ℤ (z FinSubOneFinSub.g) * Algebra.norm ℤ (z FinSubOneFinSub.fn145) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure RelEvalEq (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (arg47 : Fin d → Fin q)
    (M M₀ : ℤ)
    (f3 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : FinSubOneFinSub N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (fieldKappaMulMulAdd N q d t (𝓞 F) B arg47 M M₀ f3 j₁ j₂ x) = 0
  coeff : ∀ x a, NSFactPrimeField.logMaxOne ((fieldKappaMulMulAdd N q d t (𝓞 F) B arg47 M M₀ f3 j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, NSFactPrimeField.logMaxOne (z l) ≤ absInlEq12 N q d t c h' l * J
  weight : ∀ l, absInlEq12 N q d t c h' l ≤ addMulAddAddMulAddAdd N q d t u
  fn222 : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  le25 : f3 ≤ d
  ne6 : j₁ ≠ j₂
  field20 : ∀ j ≤ d, Arithmetic2.logPlus (Algebra.norm ℤ (z (absZeroEq19 j))) ≤ (addMulAddAddMulAddAdd N q d t u : ℝ) * J ∧ 0 ≤
          absZeroEq24 N q d t u h' j ∧
    absZeroEq24 N q d t u h' j + 1 / (addMulAddAddMulAddAdd N q d t u : ℝ) ≤
        absZeroEq13 N q d t u j * (Arithmetic2.logPlus (Algebra.norm ℤ (z (absZeroEq19 j))) / J)
  ne : normMulNorm2 z B M M₀ ≠ 0
  small : Arithmetic2.logPlus (normMulNorm2 z B M M₀) ≤ (addMulAddAddMulAddAdd N q d t u : ℝ) * J
end Field

def LeImpField7 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (f4 : InfinitePlace F → Fin q) (f5 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, sumFinMul B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    sumMemSumMulLog T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (sumFinMul B (f4 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (sumFinMul B (f5 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - sumMemSum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * oneAddLog B ≤ J →
    (mulMulAddMul N q t : ℝ) * Real.log (prodMemAbsNorm T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
        J / ((u : ℝ) + 1) < affineHeight2 ξ →
    ∃ (z : FinSubOneFinSub N q d → 𝓞 F) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (f3 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), RelEvalEq N q d t u B arg47 M M₀ f3 j₁ j₂ c' h'
          ((cF N q d t u : ℝ) * oneAddLog B) J z

def LeImpOne11 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (FinSubOneFinSub N q d) ≤ addMulAddAddMulAddAdd N q d t u ∧ Fintype.card (FinSubOne N q d) ≤ addMulAddAddMulAddAdd N q d t u ∧
    d + 1 ≤ addMulAddAddMulAddAdd N q d t u ∧ mulAddPowMul N q t + 1 ≤ addMulAddAddMulAddAdd N q d t u ∧ (∀ j ≤ d, absZeroEq13 N q d t u j ≤ addMulAddAddMulAddAdd N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ)
        (f3 : ℕ)
      (j₁ j₂ : Fin N) (x : FinSubOne N q d),
      (fieldKappaMulMulAdd N q d t R B arg47 M M₀ f3 j₁ j₂ x).totalDegree ≤ addMulAddAddMulAddAdd N q d t u

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
