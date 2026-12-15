import Arithmetic.ExplicitBounds.NSFactPrimeLt.FinEqTrueImpZero

open scoped NNReal
namespace ExplicitBounds2.NSFactPrimeLt

variable [Pred13]

theorem fintypeOne : FintypeOneLe := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ Pred13.sz k := by have := Pred13.le24 k; omega
  have hM : ∀ m : ι, maxOneGe x m ≤ 1 := fun m => by
    unfold maxOneGe
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show fn96 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end ExplicitBounds2.NSFactPrimeLt
