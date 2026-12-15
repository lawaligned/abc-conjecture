import Arithmetic.E.RatCriterion
import Arithmetic.ExplicitBounds.NSAux.EqInlSub

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSAbsInlEq3
open CoreLib Arithmetic2 Arithmetic2.E MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}

open Classical in
def absInlEqGtZero (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (pl : ℕ → φ → ι) : NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k) → NSAux11.Struct16 ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l =>
    NSAux11.absEqZero (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def absInrInl2 (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) :
    NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k) → NSAux11.Struct16 ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0

end

end ExplicitBounds2.NSAbsInlEq3
