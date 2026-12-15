import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa8
import Arithmetic.Roth.Subspace.Kappa
import Arithmetic.NSFactPrimeField.FinPowAddOneNamespace
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial _root_.NumberField Arithmetic2

def absInlKappa13KappaMul (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d
    → Fin q)
    (M M₀ : ℤ) (f3 : ℕ) (j₁ j₂ : Fin N) : FinSubOne2 N q d (kappa5 N t) → MvPolynomial (FinSubOne3 N q d (kappa5
        N t)) R :=
  absInlEq28 R B arg47 M M₀ f3 j₁ j₂ (kappa13 N q d t) (kappa9MulSumSubOne N q t) (kappa15 N q t)

def nullEqFin2 (p : ℕ) [Fact p.Prime] (N q d r₁ : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (m k : ℕ)
    (ρ : FinSubOne2 N q d r₁ → MvPolynomial (FinSubOne3 N q d r₁) R) (τ : FinSubOne3 N q d r₁ → ℝ) (γ : ℕ → ℝ) (g :
        ℕ → ℕ) :
    ℕ → Submodule (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d r₁ × Fin d => m) :=
  null (ι := FinSubOne3 N q d r₁ × Fin d) (κ := FinSubOne2 N q d r₁ × Fin d) (φ := Unit) p (ModP.Fbar p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => genPt p (fun _ : FinSubOne3 N q d r₁ × Fin d => m) (ModP.Fbar p) (l, x.2)) (ρ
          x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, inclOf p _ _ (X (absZeroEq18 j, i))) ^ g j)

def LeImpOne8 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (f3 : ℕ) (j₁ j₂ : Fin N),
    f3 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    inclOf p _ (ModP.Fbar p)
            (∏ i, X (FinSubOne3.fn235, i) ^ kappa12 N q d t * X (FinSubOne3.g, i) ^ kappa16 N q d t * X (FinSubOne3.fn145, i) ^ ex
                i) ∈
      nullEqFin2 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u)
        (absInlKappa13KappaMul N q d t R B arg47 M M₀ f3 j₁ j₂) (absInlEq15 N q d t c h') (absZeroEqGtMul N q d t u h') (absZeroEqGtKappa12 N q d
            t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def normMulNorm {N q d r₁ : ℕ} (z : FinSubOne3 N q d r₁ → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀
    : ℤ) : ℤ :=
  Algebra.norm ℤ (z FinSubOne3.fn235) * Algebra.norm ℤ (z FinSubOne3.g) * Algebra.norm ℤ (z FinSubOne3.fn145) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure RelEvalEqZeroCoeff (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (arg47 : Fin d → Fin q) (M
    M₀ : ℤ)
    (f3 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : FinSubOne3 N q d (kappa5 N t) → 𝓞
             F) : Prop where
  rel : ∀ x, eval z (absInlKappa13KappaMul N q d t (𝓞 F) B arg47 M M₀ f3 j₁ j₂ x) = 0
  coeff : ∀ x a, NSFactPrimeField.logMaxOne ((absInlKappa13KappaMul N q d t (𝓞 F) B arg47 M M₀ f3 j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, NSFactPrimeField.logMaxOne (z l) ≤ absInlEq15 N q d t c h' l * J
  weight : ∀ l, absInlEq15 N q d t c h' l ≤ kappa22 N q d t u
  fn222 : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  le25 : f3 ≤ d
  ne6 : j₁ ≠ j₂
  field20 : ∀ j ≤ d, Arithmetic2.logPlus (Algebra.norm ℤ (z (absZeroEq18 j))) ≤ (kappa22 N q d t u :
          ℝ) * J ∧ 0 ≤ absZeroEqGtMul N q d t u h' j ∧
    absZeroEqGtMul N q d t u h' j + 1 / (kappa22 N q d t u : ℝ) ≤ absZeroEqGtKappa12 N q d t u j * (Arithmetic2.logPlus (Algebra.norm ℤ
        (z (absZeroEq18 j))) / J)
  ne : normMulNorm z B M M₀ ≠ 0
  small : Arithmetic2.logPlus (normMulNorm z B M M₀) ≤ (kappa22 N q d t u : ℝ) * J
end Field

def LeImpField2 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
        1) < affineHeight2 ξ →
    ∃ (z : FinSubOne3 N q d (kappa5 N t) → 𝓞 F) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (f3 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), RelEvalEqZeroCoeff N q d t u B arg47 M M₀ f3 j₁ j₂ c' h' ((cF N q d t u :
          ℝ) * oneAddLog B) J z

def LeImpOne15 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (FinSubOne3 N q d (kappa5 N t)) ≤ kappa22 N q d t u ∧ Fintype.card (FinSubOne2 N q d (kappa5 N
        t)) ≤ kappa22 N q d t u ∧
    d + 1 ≤ kappa22 N q d t u ∧ kappa10 N q t + 1 ≤ kappa22 N q d t u ∧ (∀ j ≤ d, absZeroEqGtKappa12 N q d t u j ≤ kappa22 N q d
        t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ :
        ℤ) (f3 : ℕ)
      (j₁ j₂ : Fin N) (x : FinSubOne2 N q d (kappa5 N t)),
      (absInlKappa13KappaMul N q d t R B arg47 M M₀ f3 j₁ j₂ x).totalDegree ≤ kappa22 N q d t u

def FieldNumberFieldFinImpMatrix : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ oneAddLog B

end ExplicitBounds2.SubspaceTheorem2
