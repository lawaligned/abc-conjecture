module

public import Arithmetic.CoreLib.ConvexityImports
public import Arithmetic.CoreLib.JetTheory.AllAtoms

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

def numAtoms {α : Type} : Term α → ℕ
  | .atom _ => 1
  | .sup x y => numAtoms x + numAtoms y
  | .inf x y => numAtoms x + numAtoms y
theorem numAtoms_map_eq_numAtoms {α β : Type} (f : α → β) (x : Term α) : numAtoms (x.map f) = numAtoms x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· + ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· + ·) ih ih'

variable {L L' : Type} [ValLattice L] [ValLattice L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}

theorem one_le_numAtoms (x : Term α) : 1 ≤ numAtoms x := by
  induction x with
  | atom a => exact le_rfl
  | sup x y ih _ => exact ih.trans (Nat.le_add_right ..)
  | inf x y ih _ => exact ih.trans (Nat.le_add_right ..)

private theorem aux350 {q : α → Prop} {x : Term α} (hx : x.AllAtoms q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1

private theorem spread_le_spread_add_spread4 (a a' b b' : L) : ModularVal.spread (a ⊔ b) (a' ⊔ b') ≤ ModularVal.spread a a' + ModularVal.spread b b' := by
  have h := ModularVal.spread_le_spread7 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [ModularVal.le_add18 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), ModularVal.spread_le_spread7 a a' b]

private theorem spread_le_spread_add_spread3 (a a' b b' : L) : ModularVal.spread (a ⊓ b) (a' ⊓ b') ≤ ModularVal.spread a a' + ModularVal.spread b b' := by
  have h := ModularVal.spread_le_spread4 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [ModularVal.le_add18 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), ModularVal.spread_le_spread4 a a' b]

private theorem aux326 (a a' b b' : L) :
    |ModularVal.rel a b - ModularVal.rel a' b'| ≤ ModularVal.spread a a' + ModularVal.spread b b' := by
  rw [ModularVal.spread_eq_rel_add, ModularVal.spread_eq_rel_add, abs_le]
  constructor <;> linarith [ModularVal.rel_le_rel_add_rel a a' b, ModularVal.rel_le_rel_add_rel a' b' b, ModularVal.rel_le_rel_add_rel a' a b',
    ModularVal.rel_le_rel_add_rel a b b', ModularVal.zero_le_rel a a', ModularVal.zero_le_rel a' a, ModularVal.zero_le_rel b b',
    ModularVal.zero_le_rel b' b]

private theorem spread_le_mul (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L} (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) : ModularVal.spread (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  have hO : O ≤ S ⊔ S' := h.1.trans le_sup_left
  have mono : ∀ T, T ≤ S ⊔ S' → f T ≤ f (S ⊔ S') := fun T hT => by
    rw [← inf_eq_left, ← inf T _ hO, inf_eq_left.2 hT]
  have e₁ := abs_le.1 (len _ hO (sup_le h.2 h'.2))
  have e₂ := abs_le.1 (len _ (le_inf h.1 h'.1) (inf_le_left.trans h.2))
  have e₃ := abs_le.1 (len _ h.1 h.2)
  have e₄ := abs_le.1 (len _ h'.1 h'.2)
  rw [inf S S' h'.1] at e₂
  rw [ModularVal.spread_eq_spread2, ModularVal.spread_eq_sub (sup_le (mono S le_sup_left) (mono S' le_sup_right))]
  linarith [ModularVal.modular S S', ModularVal.modular (f S) (f S')]

theorem le_eval_and_eval (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : Term α}
    (hx : x.AllAtoms fun a => (O ≤ s a ∧ s a ≤ M) ∧ ModularVal.spread (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ ModularVal.spread (f (x.eval s)) (x.eval b) ≤ (5 * numAtoms x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := aux350 hx
    exact (ModularVal.zero_le_spread2 ..).trans ha
  induction x with
  | atom a => exact ⟨hx.1, hx.2.trans_eq (by simp only [numAtoms]; push_cast; ring)⟩
  | sup x y ih ih' =>
    obtain ⟨h6, natDegreeLe⟩ := ih hx.1
    obtain ⟨my, natDegreeLe2⟩ := ih' hx.2
    refine ⟨⟨h6.1.trans le_sup_left, sup_le h6.2 my.2⟩, ?_⟩
    have h₁ := spread_le_mul inf len h6 my
    have h₂ := spread_le_spread_add_spread4 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have h₃ := ModularVal.le_add18 (f (x.eval s ⊔ y.eval s)) (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)
    simp only [Term.eval, numAtoms]
    push_cast
    linarith
  | inf x y ih ih' =>
    obtain ⟨h6, natDegreeLe⟩ := ih hx.1
    obtain ⟨my, natDegreeLe2⟩ := ih' hx.2
    refine ⟨⟨le_inf h6.1 my.1, inf_le_left.trans h6.2⟩, ?_⟩
    have h₂ := spread_le_spread_add_spread3 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    simp only [Term.eval, numAtoms, inf _ _ my.1]
    push_cast
    linarith

theorem aux300 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : Term α}
    (hx : x.AllAtoms fun a => (O ≤ s a ∧ s a ≤ M) ∧ ModularVal.spread (f (s a)) (b a) ≤ e)
    (hy : y.AllAtoms fun a => (O ≤ s a ∧ s a ≤ M) ∧ ModularVal.spread (f (s a)) (b a) ≤ e) :
    |ModularVal.rel (x.eval s) (y.eval s) - ModularVal.rel (x.eval b) (y.eval b)| ≤ 5 * (numAtoms x + numAtoms y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := aux350 hx
    exact (ModularVal.zero_le_spread2 ..).trans ha
  obtain ⟨h6, natDegreeLe⟩ := le_eval_and_eval inf len hx
  obtain ⟨my, natDegreeLe2⟩ := le_eval_and_eval inf len hy
  have e₁ := abs_le.1 (len _ h6.1 h6.2)
  have e₂ := abs_le.1 (len _ (le_inf h6.1 my.1) (inf_le_left.trans h6.2))
  have e₃ := abs_le.1 (aux326 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  rw [inf _ _ my.1] at e₂
  simp only [ModularVal.rel] at e₃ ⊢
  rw [abs_le]
  constructor <;> linarith

end CoreLib.JetTheory.TransferProp
