import Arithmetic.V.EffectiveForm.Count

section

noncomputable section

namespace ExplicitBounds2.NSAlgOfSize.NS17.Pred13
open MvPolynomial

def CommRingFieldCharZero : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N]
    [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

end ExplicitBounds2.NSAlgOfSize.NS17.Pred13
