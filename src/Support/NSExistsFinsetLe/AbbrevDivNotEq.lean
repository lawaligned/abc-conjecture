module
public import Support.NSExistsFinsetLe.Injective
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace NSExistsFinsetLe
open Finset NSAux31
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {D arg74 X : Type} [Fintype D] [Fintype arg74]

abbrev fn297 (D arg74 : Type) := (Bool × D × D) ⊕ arg74
abbrev abbrevDivNotEq (D arg74 : Type) := D × D × D × arg74
abbrev divNotOne (D arg74 : Type) := {k : D × fn297 D arg74 × fn297 D arg74 // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def oneInlFalse (g : abbrevDivNotEq D arg74) : D × fn297 D arg74 × fn297 D arg74 := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
def oneInlTrueOneInr (g : abbrevDivNotEq D arg74) : D × fn297 D arg74 × fn297 D arg74 := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
lemma elim_oneInl_divNot_abbrevDiv : (Sum.elim Subtype.val (Sum.elim oneInlFalse oneInlTrueOneInr) :
    divNotOne D arg74 ⊕ abbrevDivNotEq D arg74 ⊕ abbrevDivNotEq D arg74 → D × fn297 D arg74 × fn297 D arg74).Bijective := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) (⟨a', ha'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩) h <;>
      simp [oneInlFalse, oneInlTrueOneInr] at h ⊢ <;> grind
  · rintro ⟨k, ⟨_ | _, t, u⟩ | a, b | b⟩
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, k, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (k, t, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

def absTrueInl : Bool → fn297 D arg74 → fn297 D arg74
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma absTrue_eq (b) (l : fn297 D arg74) : absTrueInl b (absTrueInl b l) = l := by cases b <;> rcases l with ⟨s, t, u⟩ | _ <;> rfl
@[simp] lemma absTrue_eq_inr_eq (b) (l : arg74) : absTrueInl (D := D) b (.inr l) = .inr l := by cases b <;> rfl
def oneRcasesAbs (b b' : Bool) (k : divNotOne D arg74) : divNotOne D arg74 := ⟨(k.1.1, absTrueInl b k.1.2.1, absTrueInl b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma involutive_divNot_eq_gt (b : Bool) (b' : D → Bool) : Function.Involutive fun k : divNotOne D arg74 => oneRcasesAbs b (b' k.1.1) k :=
  fun k => by simp [oneRcasesAbs]
def eqGt13 (π : D → Equiv.Perm X) : fn297 D arg74 → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
def fn61 (g : abbrevDivNotEq D arg74) : Fin 4 → fn297 D arg74 := ![(oneInlFalse g).2.1, (oneInlTrueOneInr g).2.1, .inr g.2.2.2, .inr g.2.2.2]
def oneDefImp (π : D → Equiv.Perm X) (g : abbrevDivNotEq D arg74) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

def elimEqGtCondEqGt (π : D → Equiv.Perm X) : divNotOne D arg74 ⊕ abbrevDivNotEq D arg74 → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (eqGt13 π k.1.2.2 * π k.1.1) (eqGt13 π k.1.2.1)) fun g b => π (cond b g.2.1 g.1)

end
end NSExistsFinsetLe
