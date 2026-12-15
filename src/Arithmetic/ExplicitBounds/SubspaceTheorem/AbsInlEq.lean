import Arithmetic.ExplicitBounds.SubspaceTheorem.AbsInlEqGtSub
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open MvPolynomial

abbrev FinImpFinAddOne (N q r₁ : ℕ) : Type := Fin q × (Fin N → Fin (r₁ + 1))

abbrev FinSubOne3 (N q d r₁ : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ FinImpFinAddOne N q r₁ ⊕
    (FinImpFinAddOne N q r₁ × Fin N × Fin (N - 1)) ⊕ FinImpFinAddOne N q r₁ ⊕ Fin 8

namespace FinSubOne3
variable {N q d r₁ : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : FinSubOne3 N q d r₁ := .inl (b, i)
abbrev f670928 (ρ : Fin d) : FinSubOne3 N q d r₁ := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : FinSubOne3 N q d r₁ := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : FinSubOne3 N q d r₁ := .inr (.inr (.inr (.inl ρ)))
abbrev u (g : FinImpFinAddOne N q r₁) : FinSubOne3 N q d r₁ := .inr (.inr (.inr (.inr (.inl g))))
abbrev y' (g : FinImpFinAddOne N q r₁) (i : Fin N) (b : Fin (N - 1)) : FinSubOne3 N q d r₁ :=
  .inr (.inr (.inr (.inr (.inr (.inl (g, i, b))))))
abbrev A (g : FinImpFinAddOne N q r₁) : FinSubOne3 N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))
abbrev one_one (k : Fin 8) : FinSubOne3 N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev fn55 : FinSubOne3 N q d r₁ := one_one 0
abbrev fn235 : FinSubOne3 N q d r₁ := one_one 1
abbrev eq12 : FinSubOne3 N q d r₁ := one_one 2
abbrev a : FinSubOne3 N q d r₁ := one_one 3
abbrev fn145 : FinSubOne3 N q d r₁ := one_one 4
abbrev g : FinSubOne3 N q d r₁ := one_one 5
abbrev eq36 : FinSubOne3 N q d r₁ := one_one 6
abbrev oneOneFinSubAbbrevFinSubEq : FinSubOne3 N q d r₁ := one_one 7
end FinSubOne3

abbrev FinSubOne2 (N q d r₁ : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (FinImpFinAddOne N q r₁ × Fin N × Fin (N - 1)) ⊕ Fin 4

section
variable (R : Type) [CommRing R] {N q d r₁ : ℕ}

def sumFinMulDefFin (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (FinSubOne3 N q d r₁) R :=
  ∑ j : Fin N, C (B f i j) * X (FinSubOne3.y b j)

def subOnePow4 (j : Fin N) : MvPolynomial (FinSubOne3 N q d r₁) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) =>
    (X (FinSubOne3.y b (oneLtOne j i)) : MvPolynomial (FinSubOne3 N q d r₁) R))

def prodMemErasePowDef (G : FinImpFinAddOne N q r₁ → ℕ) (g : FinImpFinAddOne N q r₁) : MvPolynomial (FinSubOne3 N q d r₁) R :=
  ∏ g' ∈ Finset.univ.erase g, X (FinSubOne3.u g') ^ G g'

def absInlEq28 (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂
    : Fin N)
    (e : ℕ) (G : FinImpFinAddOne N q r₁ → ℕ) (f3 : ℕ) : FinSubOne2 N q d r₁ → MvPolynomial (FinSubOne3 N q d r₁) R
  | .inl (ρ, i, b) => X (FinSubOne3.n ρ i b) - X (FinSubOne3.f670928 ρ) * sumFinMulDefFin R B (arg47 ρ) i b
  | .inr (.inl ρ) => X (FinSubOne3.n' ρ) - X (FinSubOne3.f670928 ρ) * X FinSubOne3.fn55
  | .inr (.inr (.inl k)) =>
    ![X FinSubOne3.fn235 - (∑ ρ : Fin d, X (FinSubOne3.f670928 ρ)) ^ e * X FinSubOne3.fn55,
      X FinSubOne3.eq12 - X FinSubOne3.fn235 * ∏ g : FinImpFinAddOne N q r₁, X (FinSubOne3.u g) ^ G g] k
  | .inr (.inr (.inr (.inl (g, i, b)))) =>
    C (M : R) ^ r₁ * sumFinMulDefFin R B g.1 i b - X (FinSubOne3.u g) ^ (g.2 i : ℕ) * X (FinSubOne3.y' g i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ g : FinImpFinAddOne N q r₁, X (FinSubOne3.A g) * prodMemErasePowDef R G g) - C (M : R) ^ f3,
      C (M₀ : R) * subOnePow4 R j₁ - X FinSubOne3.g * X FinSubOne3.a,
      C (M₀ : R) * (subOnePow4 R j₂ + C (n2 : R) * subOnePow4 R j₁) - X FinSubOne3.g * X FinSubOne3.fn145,
      X FinSubOne3.eq36 * X FinSubOne3.a + X FinSubOne3.oneOneFinSubAbbrevFinSubEq * X FinSubOne3.fn145 - C (M₀ : R)] k
end

def absZeroEq18 {N q d r₁ : ℕ} : ℕ → FinSubOne3 N q d r₁
  | 0 => FinSubOne3.eq12
  | _ + 1 => FinSubOne3.fn145

end ExplicitBounds2.SubspaceTheorem2
