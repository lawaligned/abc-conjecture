import Arithmetic.Roth.Subspace.MaxOneISup
import Arithmetic.Criterion
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open MvPolynomial

abbrev FinSubOneFinSub (N q d : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ (Fin q × Fin N) ⊕
    (Fin q × Fin N × Fin (N - 1)) ⊕ Fin q ⊕ Fin 8

namespace FinSubOneFinSub
variable {N q d : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : FinSubOneFinSub N q d := .inl (b, i)
abbrev f670928 (ρ : Fin d) : FinSubOneFinSub N q d := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : FinSubOneFinSub N q d := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : FinSubOneFinSub N q d := .inr (.inr (.inr (.inl ρ)))
abbrev u (f : Fin q) (i : Fin N) : FinSubOneFinSub N q d := .inr (.inr (.inr (.inr (.inl (f, i)))))
abbrev y' (f : Fin q) (i : Fin N) (b : Fin (N - 1)) : FinSubOneFinSub N q d := .inr (.inr (.inr (.inr (.inr
    (.inl (f, i, b))))))
abbrev A (f : Fin q) : FinSubOneFinSub N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
abbrev one_one (k : Fin 8) : FinSubOneFinSub N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev fn55 : FinSubOneFinSub N q d := one_one 0
abbrev fn235 : FinSubOneFinSub N q d := one_one 1
abbrev eq12 : FinSubOneFinSub N q d := one_one 2
abbrev a : FinSubOneFinSub N q d := one_one 3
abbrev fn145 : FinSubOneFinSub N q d := one_one 4
abbrev g : FinSubOneFinSub N q d := one_one 5
abbrev eq36 : FinSubOneFinSub N q d := one_one 6
abbrev oneOneFinSubAbbrevFinSubEq : FinSubOneFinSub N q d := one_one 7
end FinSubOneFinSub

abbrev FinSubOne (N q d : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (Fin q × Fin N × Fin (N - 1)) ⊕ Fin 4

def oneLtOne {N : ℕ} (j : Fin N) (i : Fin (N - 1)) : Fin N :=
  ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩

section
variable (R : Type) [CommRing R] {N q d : ℕ}

def fn89 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (FinSubOneFinSub N q d) R :=
  ∑ j : Fin N, C (B f i j) * X (FinSubOneFinSub.y b j)

def subOnePow3 (j : Fin N) : MvPolynomial (FinSubOneFinSub N q d) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (FinSubOneFinSub.y b (oneLtOne j i)) :
      MvPolynomial (FinSubOneFinSub N q d) R))

def fn135 (f : Fin q) : MvPolynomial (FinSubOneFinSub N q d) R :=
  ∏ f' ∈ Finset.univ.erase f, ∏ i : Fin N, X (FinSubOneFinSub.u f' i)

def absInlEqGtSub (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ :
    Fin N)
    (e G r : ℕ) : FinSubOne N q d → MvPolynomial (FinSubOneFinSub N q d) R
  | .inl (ρ, i, b) => X (FinSubOneFinSub.n ρ i b) - X (FinSubOneFinSub.f670928 ρ) * fn89 R B (arg47 ρ) i b
  | .inr (.inl ρ) => X (FinSubOneFinSub.n' ρ) - X (FinSubOneFinSub.f670928 ρ) * X FinSubOneFinSub.fn55
  | .inr (.inr (.inl k)) =>
    ![X FinSubOneFinSub.fn235 - (∑ ρ : Fin d, X (FinSubOneFinSub.f670928 ρ)) ^ e * X FinSubOneFinSub.fn55,
      X FinSubOneFinSub.eq12 - X FinSubOneFinSub.fn235 * ∏ f : Fin q, ∏ i : Fin N, X (FinSubOneFinSub.u f i) ^ G] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * fn89 R B f i b - X (FinSubOneFinSub.u f
      i) ^ r * X (FinSubOneFinSub.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (FinSubOneFinSub.A f) * fn135 R f) - C (M : R),
      C (M₀ : R) * subOnePow3 R j₁ - X FinSubOneFinSub.g * X FinSubOneFinSub.a,
      C (M₀ : R) * (subOnePow3 R j₂ + C (n2 : R) * subOnePow3 R j₁) - X FinSubOneFinSub.g * X FinSubOneFinSub.fn145,
      X FinSubOneFinSub.eq36 * X FinSubOneFinSub.a + X FinSubOneFinSub.oneOneFinSubAbbrevFinSubEq * X FinSubOneFinSub.fn145 - C (M₀ : R)] k
end

def absZeroEq19 {N q d : ℕ} : ℕ → FinSubOneFinSub N q d
  | 0 => FinSubOneFinSub.eq12
  | _ + 1 => FinSubOneFinSub.fn145

end ExplicitBounds2.SubspaceTheorem2
