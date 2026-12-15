import Arithmetic.ExplicitBounds.NSAddCardAdd.AddCardAdd
import Arithmetic.V.EffectiveForm.Tangent

noncomputable section

namespace ExplicitBounds2.NSAddCardAdd.NSAndJumpOne2

open _root_.AbcStatement2 NumberField MvPolynomial Module

def FintypeDecidableEqFintype8 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : FintypeFinsetImp σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (ρ i)) → S.CardLeAndBounded2And g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Arithmetic2.V.EffectiveForm.Tangent ρ x v →
        S.NotMemAndNotMem c (x ∘ .inl) →
        ExistsInfinitePlaceImp g x v → G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
          Arithmetic2.V.EffectiveForm.Exceptional (G g) (x ∘ .inl) ∨
            ∃ (S' : FintypeFinsetImp σ) (c' : S'.γ → F), S'.CardLeAndBounded2And (G g) ∧
            S'.NotMemAndNotMem c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def AndJumpOneImpFintypeFieldImp : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.AndJumpPow 1 G G' → Arithmetic2.V.EffectiveForm.FintypeFieldNumberField G → FintypeDecidableEqFintype10 G → FintypeDecidableEqFintype8 G'

def AndJumpOneImpFintypeDecidableImp : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.AndJumpPow 1 G G' → FintypeDecidableEqFintype8 G → FintypeDecidableEqFintype7 G'

theorem andJump (field133 : Arithmetic2.V.EffectiveForm.AndImpLt) (level : AndJumpOneImpFintypeFieldImp)
    (final : AndJumpOneImpFintypeDecidableImp) :
    AndJumpImpFintypeField :=
  fun G _ h next step => final _ _ ((field133 G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end ExplicitBounds2.NSAddCardAdd.NSAndJumpOne2
