module
public import Support.NSAux.Struct.MulFinGenPtBoolEq

@[expose] public section

namespace NSAux31
open Finset
set_option linter.unusedSectionVars false

section
variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β] {P : α → Prop} {Q : β → Prop}
lemma ExistsFinImpAndEq.ofData {ι : Type} [Fintype ι] (t : ι → α) (h : ∀ i, P (t i)) {r F}
    (hr : Fintype.card ι = r) (hF : F = ∑ i, t i) : ExistsFinImpAndEq P r F :=
  ⟨fun i => t ((Fintype.equivFinOfCardEq hr).symm i), fun _ => h _, by
    rw [hF, Equiv.sum_comp]⟩
lemma ExistsFinImpAndEq.add {r s F G} (h : ExistsFinImpAndEq P r F) (h' : ExistsFinImpAndEq P s G) : ExistsFinImpAndEq P (r + s) (F + G) := by
  obtain ⟨t, ht, rfl⟩ := h; obtain ⟨u, hu, rfl⟩ := h'
  exact ExistsFinImpAndEq.ofData (Sum.elim t u) (by rintro (i | i); exacts [ht i, hu i]) (by simp) (by simp)
end

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : FinFintypeImpAttributeFin K V → ℝ}

end NSAux31
