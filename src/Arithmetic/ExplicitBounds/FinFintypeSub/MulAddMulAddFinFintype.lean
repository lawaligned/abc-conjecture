import Arithmetic.ExplicitBounds.NSAddLePow.Regular

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V.EffectiveForm NS393.NSAddLePow

def MvPolynomialBounded2Imp (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, Bounded2 g h → aeval y h = 0 → aeval w h = 0

abbrev Def5 (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def eq22 {ι S : Type} {s s' r' : ℕ} (z : ImpFinImpFinImp ι s s' r' S) : Def5 ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def eqGtInlEqGt (ι : Type) (s s' r' : ℕ) : ImpFinImpFinImp ι s s' r' (MvPolynomial (Def5 ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def mulAddOne3 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def addMulAdd4 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def addOneMulAddDef (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def mulAddMulAddFinFintype (N g W D l' : ℕ) : ℕ := 4 * (addMulAdd4 N W D l' + addOneMulAddDef N g + N * N + 4)

end ExplicitBounds2.NS393.FinFintypeSub
