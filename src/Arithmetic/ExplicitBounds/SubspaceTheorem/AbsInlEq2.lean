import Arithmetic.ExplicitBounds.SubspaceTheorem.AbsInlEqGtSub

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open MvPolynomial

variable (R : Type) [CommRing R] {N q d : ℕ}

def prodFinPow (G : ℕ) (f : Fin q) : MvPolynomial (FinSubOneFinSub N q d) R := ∏ i : Fin N, X (FinSubOneFinSub.u f i) ^ G

def prodMemEraseProdFinDef (G : ℕ) (f : Fin q) : MvPolynomial (FinSubOneFinSub N q d) R := ∏ f' ∈ Finset.univ.erase f, prodFinPow R G f'

def absInlEq29 (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ)
    (j₁ j₂ : Fin N)
    (e G f3 r : ℕ) : FinSubOne N q d → MvPolynomial (FinSubOneFinSub N q d) R
  | .inl (ρ, i, b) => X (FinSubOneFinSub.n ρ i b) - X (FinSubOneFinSub.f670928 ρ) * fn89 R B (arg47 ρ) i b
  | .inr (.inl ρ) => X (FinSubOneFinSub.n' ρ) - X (FinSubOneFinSub.f670928 ρ) * X FinSubOneFinSub.fn55
  | .inr (.inr (.inl k)) =>
    ![X FinSubOneFinSub.fn235 - (∑ ρ : Fin d, X (FinSubOneFinSub.f670928 ρ)) ^ e * X FinSubOneFinSub.fn55,
      X FinSubOneFinSub.eq12 - X FinSubOneFinSub.fn235 * ∏ f : Fin q, prodFinPow R G f] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * fn89 R B f i b - X (FinSubOneFinSub.u f i) ^ r * X
      (FinSubOneFinSub.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (FinSubOneFinSub.A f) * prodMemEraseProdFinDef R G f) - C (M : R) ^ f3,
      C (M₀ : R) * subOnePow3 R j₁ - X FinSubOneFinSub.g * X FinSubOneFinSub.a,
      C (M₀ : R) * (subOnePow3 R j₂ + C (n2 : R) * subOnePow3 R j₁) - X FinSubOneFinSub.g * X FinSubOneFinSub.fn145,
      X FinSubOneFinSub.eq36 * X FinSubOneFinSub.a + X FinSubOneFinSub.oneOneFinSubAbbrevFinSubEq * X FinSubOneFinSub.fn145 - C (M₀ : R)] k

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
