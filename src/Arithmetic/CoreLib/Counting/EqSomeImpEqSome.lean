module

public import Arithmetic.CoreLib.Counting.Lemmas7

@[expose] public section

namespace CoreLib.Counting.Place2
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.fn283

variable {O P Q G J J' : Type}

abbrev eqEq9 [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := one3 (fun _ => 1) φ v (some p)

def EqSomeImpEqSome (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma eqEq_eq_sum_indic (φ : O → Option P) (v : O → F) (p : P) : eqEq9 φ v p = ∑ o, indic (φ o = some p) * v o := by
  simp [eqEq9, one3]

lemma eqEq_eq13 (h : EqSomeImpEqSome φ) {o : O} (e : φ o = some p) : eqEq9 φ v p = v o := by
  rw [eqEq_eq_sum_indic, Fintype.sum_eq_single o fun o' n => by rw [indic_eq_zero fun e' => n (h _ _ _ e' e), zero_mul]]
  simp [e]

lemma eqEq_eq_zero7 (e : ∀ o, φ o ≠ some p) : eqEq9 φ v p = 0 := by
  rw [eqEq_eq_sum_indic]; exact sum_eq_zero fun o _ => by rw [indic_eq_zero (e o), zero_mul]

lemma eq_some2 (e : eqEq9 φ v p = 1) : ∃ o, φ o = some p := by
  by_contra h
  rw [eqEq_eq_zero7 fun o e => h ⟨o, e⟩] at e
  exact zero_ne_one e

lemma eqEq_eq_eqEq12 {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : eqEq9 φ v p = eqEq9 φ' v q := by
  simp only [eqEq_eq_sum_indic, e]

lemma eqEq_eq_eqEq_eq [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    eqEq9 ψ (eqEq9 φ v) q = eqEq9 (fun o => (φ o).bind ψ) v q := by
  simp only [eqEq_eq_sum_indic, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  cases h : φ o with
  | none => simp
  | some p => simp [indic_eq_one_prj]
end

def fn33 (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma eq_some_iff_eq {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : fn33 Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold fn33
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma EqSomeImpEqSome.fn33 {Ψ : O → Option (G × (J ⊕ P))} (h : EqSomeImpEqSome Ψ) : EqSomeImpEqSome (fn33 Ψ) := fun a b p e e' =>
  h a b _ (eq_some_iff_eq.1 e) (eq_some_iff_eq.1 e')

def aux6 (Ψ : O → Option (G × (J ⊕ P))) (f3 : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (f3 (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {f3 : G × J → Option (G × Q)} {o : O} {g : G}

lemma aux_eq_some_inl {q : Q} : aux6 Ψ f3 o = some (g, .inl q) ↔ (fn33 Ψ o).bind f3 = some (g, q) := by
  unfold aux6 fn33
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma aux_eq_some_inr {j : P} : aux6 Ψ f3 o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold aux6
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma EqSomeImpEqSome.aux6 (h : EqSomeImpEqSome Ψ) (h' : EqSomeImpEqSome f3) : EqSomeImpEqSome (aux6 Ψ f3) := by
  rintro a b ⟨g, q | j⟩ e e'
  · obtain ⟨p, e1, e2⟩ := Option.bind_eq_some_iff.1 (aux_eq_some_inl.1 e)
    obtain ⟨p', h6, h8⟩ := Option.bind_eq_some_iff.1 (aux_eq_some_inl.1 e')
    obtain rfl := h' _ _ _ e2 h8
    exact h.fn33 _ _ _ e1 h6
  · exact h _ _ _ (aux_eq_some_inr.1 e) (aux_eq_some_inr.1 e')

lemma aux_ne_none (h : Ψ o ≠ none) (h' : ∀ p, fn33 Ψ o = some p → f3 p ≠ none) : aux6 Ψ f3 o ≠ none := by
  unfold aux6
  rcases e : Ψ o with _ | ⟨g, s | s⟩
  · exact absurd e h
  · simpa using h' (g, s) (eq_some_iff_eq.2 e)
  · simp

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma eqEq_aux_inl_eq (q : Q) : eqEq9 (aux6 Ψ f3) v (g, .inl q) = eqEq9 f3 (eqEq9 (fn33 Ψ) v) (g, q) := by
  rw [eqEq_eq_eqEq_eq]; exact eqEq_eq_eqEq12 fun _ => aux_eq_some_inl
lemma eqEq_aux_inr_eq (j : P) : eqEq9 (aux6 Ψ f3) v (g, .inr j) = eqEq9 Ψ v (g, .inr j) := eqEq_eq_eqEq12 fun _ => aux_eq_some_inr
lemma eqEq_eq_eqEq_one (p : G × J) : eqEq9 (fn33 Ψ) v p = eqEq9 Ψ v (p.1, .inl p.2) := eqEq_eq_eqEq12 fun _ => eq_some_iff_eq
end

def aux31 {T : ℕ} (d : P → BoolCube T) (φ : BoolCube T → J → Option P) (o : BoolCube T × J) : Option (BoolCube T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → BoolCube T} {φ : BoolCube T → J → Option P}
lemma aux_eq_some_iff {o : BoolCube T × J} {p : BoolCube T × P} : aux31 d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold aux31
  cases φ o.1 o.2 with
  | none => simp
  | some s => simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]; grind

lemma EqSomeImpEqSome.aux31 (h : ∀ g, EqSomeImpEqSome (φ g)) : EqSomeImpEqSome (aux31 d φ) := by
  rintro ⟨g, a⟩ ⟨g', b⟩ p e e'
  obtain ⟨e1, e2⟩ := aux_eq_some_iff.1 e
  obtain ⟨h6, h8⟩ := aux_eq_some_iff.1 e'
  obtain rfl : g = g' := add_right_cancel (e2.trans h8.symm)
  exact congrArg _ (h g a b _ e1 h6)

lemma eqEq_aux_add_eq [Fintype J] (v : BoolCube T × J → F) (g : BoolCube T) (p : P) :
    eqEq9 (aux31 d φ) v (g + d p, p) = eqEq9 (φ g) (fun a => v (g, a)) p := by
  simp only [eqEq_eq_sum_indic, aux_eq_some_iff, Fintype.sum_prod_type, add_left_inj]
  rw [Fintype.sum_eq_single g fun g' n => by simp [n]]
  simp
end

end
end CoreLib.Counting.Place2
