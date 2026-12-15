import Arithmetic.ExplicitBounds.SubspaceTheorem.MulAddPowMulMulLogSub
import Arithmetic.NSFactPrimeField.FinPowAddOneNamespace

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial _root_.NumberField Arithmetic2

def nullEqFin3 (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (m k : ℕ)
    (ρ : FinSubOne N q d → MvPolynomial (FinSubOneFinSub N q d) R)
    (τ : FinSubOneFinSub N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => m) :=
  null (ι := FinSubOneFinSub N q d × Fin d) (κ := FinSubOne N q d × Fin d) (φ := Unit) p (ModP.Fbar p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => genPt p (fun _ : FinSubOneFinSub N q d × Fin d => m) (ModP.Fbar p) (l, x.2)) (ρ x.1))
    (fun x => τ x.1) γ
    (fun j _ => (∏ i, inclOf p _ _ (X (absZeroEq19 j, i))) ^ g j)

section Field
variable {F : Type} [Field F] [NumberField F]

def normMulNormMulNorm {N q d : ℕ} (z : FinSubOneFinSub N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z FinSubOneFinSub.fn235) * Algebra.norm ℤ (z FinSubOneFinSub.g) * Algebra.norm ℤ (z FinSubOneFinSub.fn145) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

end Field

def LeImpOne12 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (FinSubOneFinSub N q d) ≤ addMulAddAddMulPowAdd N q d t u ∧ Fintype.card (FinSubOne N q d) ≤ addMulAddAddMulPowAdd N q d t u ∧
    d + 1 ≤ addMulAddAddMulPowAdd N q d t u ∧ mulAddPowMul2 N q t + 1 ≤ addMulAddAddMulPowAdd N q d t u ∧ (∀ j ≤ d, absZeroEq20 N q d t u j ≤ addMulAddAddMulPowAdd N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q)
      (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (x : FinSubOne N q d),
      (absInlEqGtSub R B arg47 M M₀ n2 j₁ j₂ (mulAddPowAddOne N q d t) (mulAddSubMul N q t) (mulAddOne12 N q t) x).totalDegree ≤ addMulAddAddMulPowAdd N q d t u

end ExplicitBounds2.SubspaceTheorem2
