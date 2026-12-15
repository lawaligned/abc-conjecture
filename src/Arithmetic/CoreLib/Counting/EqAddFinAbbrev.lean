module

public import Arithmetic.CoreLib.Counting.BoolFinMul

@[expose] public section

namespace CoreLib.Counting.NSBoolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev eq_add (x : ℕ) := Bool ⊕ Fin (x + 1)
abbrev fn298 (x : ℕ) := Bool × Fin (x + 2)
abbrev eqAddAbbrevEqAdd (x : ℕ) := eq_add x ⊕ fn298 x
abbrev eqAddFinAbbrev (x w : ℕ) := eqAddAbbrevEqAdd x ⊕ eq_add x × Fin w
abbrev boolImpGrid (x w : ℕ) := Bool → (eqAddFinAbbrev x w ⊕ (Grid x w ⊕ Struct49 x w) ⊕ Bool × Grid x w → F) → GroupRing
abbrev finBool (J T : Type) (x w : ℕ) := (J × boolFinMul (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)
abbrev finAddBool (J finAbbrevEq T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ finAbbrevEq) ⊕ J × Grid c w) ⊕ finBool J T x w → F) → GroupRing

variable {x w : ℕ} {J finAbbrevEq T L : Type} [Fintype J] [Fintype finAbbrevEq] [Fintype T] [Fintype L]
  (A : boolImpGrid x w) (fn205 : finAddBool J finAbbrevEq T x w) (actOnTheoremStruct : finAbbrevEq ↪ T) (em : eqAddAbbrevEqAdd x ↪ Fin w) (c : J → Bool ⊕ finAbbrevEq → F)

def indicFalseEq (t : Bool × L → F) : GroupRing := indic (∀ k, t (false, k) = t (true, k))
def elimCondOne (b : J → F) (p : J × (Bool ⊕ finAbbrevEq)) : F := p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def elimCondElim (u : J → eqAddFinAbbrev x w → F) (o : Option (eq_add x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r))) (c p.1 (.inl false)))
    (Function.extend actOnTheoremStruct (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def eq12 (c : Bool ⊕ finAbbrevEq → F) (u : eqAddFinAbbrev x w → F) (σ : Struct49 x w → F) (y : Grid x w → F) (t : Bool × Grid x w → F) : GroupRing :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * indicFalseEq t
  else indic (u = 0 ∧ σ = 0) * indicFalseEq t
def translate (m : J → eqAddAbbrevEqAdd x → F) (σ : J → Struct49 x w → F) (κ : fn298 x) (y : finBool J T x w → F) : GroupRing :=
  fn205 κ.2 (Sum.elim (Sum.elim (elimCondOne c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def eq14 : J → J := (inv2 c).choose
def Struct41 (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def NeZeroImp : Prop := ∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ fn94 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * fn94 a
def Eq17 : Prop := ∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def NeOneImp (act : F) (m : eqAddAbbrevEqAdd x → F) : Prop := (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  fn94 (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * fn94 fun r => m (.inl r)

lemma ne_one_iff_eq {a : F} : a ≠ 1 ↔ a = 0 := by revert a; decide
lemma eqAnd (h : one8 c) : EqAndInl c (eq14 c) := (inv2 c).choose_spec h

variable {A c} {π : J → J}
lemma eq_and_eq_imp (h : EqAndInl c π) (j) : π (π j) = j ∧ (π j = j → Struct41 c j) ∧ (π j ≠ j → (Struct41 c (π j) ↔ ¬ Struct41 c j)) := by
  have := h j; have := h (π j); have := @ne_one_iff_eq _ (c j (.inl false)); have := @ne_one_iff_eq _ (c (π j) (.inl false))
  grind [Struct41]
lemma inl_true_eq_one_and_inl_false (h : EqAndInl c π) {j} (n : π j ≠ j) (a : Struct41 c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have := h j; have := h (π j); grind [Struct41]
lemma inl_true_ne_one (h : EqAndInl c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := fun o => ((h j).2.2 o).1 (by rw [n])
lemma inl_true_eq_one (h : EqAndInl c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 :=
  ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma eq_of_one_eq (h : EqAndInl c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    one8 (fun j k => elimCondOne c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, InlTrueEqOneAnd (fun j k => elimCondOne c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k :=
  h.aux36 _ (fun i m => ⟨not_not.1 fun o => ne_one_iff_eq.2 ((a i).1 o) m, (a i).2.symm.trans m⟩) (fun _ => rfl)
    fun _ _ => .rfl
lemma eq_of_inlTrue_imp (h : EqAndInl c π) (y : J → L → F) :
    (∀ i j, InlTrueEqOneAnd c i j → ∀ k, y i k = y j k) ↔ ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k :=
  (h.aux36 c (fun _ a => ⟨a, inl_true_eq_one h a⟩) (fun _ => rfl) fun _ _ => .rfl).2 y

lemma fn191 (h1 : NeZeroImp A) {c : Bool ⊕ finAbbrevEq → F} {u σ y t} (h : eq12 A c u σ y t ≠ 0) :
    NeOneImp (c (.inl true)) (fun k => u (.inl k)) ∧ (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  have k := fun b => h1 b ((u ∘ .inl) ∘ .inl) ((u ∘ .inl) ∘ .inr) (u ∘ .inr) y σ t
  simp only [Sum.elim_comp_inl_inr] at k
  unfold eq12 at h
  split_ifs at h with a
  · exact ⟨⟨(absurd a ·), (k _ h).2.2⟩, (k _ h).1, (k _ h).2.1⟩
  · have k := k _ (left_ne_zero_of_mul h)
    exact ⟨⟨(absurd a ·), k.2.2⟩, k.1, k.2.1⟩
  · obtain ⟨rfl, rfl⟩ := aux517 (left_ne_zero_of_mul h)
    simp [NeOneImp, wt, fn94, funext_iff]

lemma prod_eqGt_elimCond_actOn {u : J → eqAddFinAbbrev x w → F} (z : ∀ j, NeOneImp (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, eqGt12 (elimCondElim actOnTheoremStruct em c u o) = indic (one8 c ∧ ∀ j, u j = u (eq14 c j)) := by
  simp only [eqGt12, prod_indic_eq_indic, Option.forall]
  refine indic_eq_indic (and_assoc.trans (and_congr (by simp only [one8, InlTrueEqOneAnd, elimCondElim, Sum.elim_inl, Sum.elim_inr, extend_zero_eq_extend]; rfl)
    .rfl) |>.trans (and_congr_right fun v => ?_))
  have h := eqAnd c v
  generalize eq14 c = π at h
  have k := fun o a => h.aux36 (V := Fin w) (fun j k => elimCondElim actOnTheoremStruct em c u o (j, .inl k)) a
    (fun _ => rfl) fun i j => extend_zero_eq_extend actOnTheoremStruct (fun k => c i (.inr k)) fun k => c j (.inr k)
  have h6 : (∀ i j, InlTrueEqOneAnd (fun j k => elimCondElim actOnTheoremStruct em c u none (j, .inl k)) i j →
      ∀ k, elimCondElim actOnTheoremStruct em c u none (i, .inr k) = elimCondElim actOnTheoremStruct em c u none (j, .inr k)) ↔
      ∀ i k, u i (.inl k) = u (π i) (.inl k) := by
    refine ((k none fun i a => ⟨a, inl_true_eq_one h a⟩).2 _).trans (forall_congr' fun i => ⟨fun e => ?_, fun e _ => ?_⟩)
    · by_cases a : c i (.inl true) = 1
      exacts [(extend_zero_eq_extend em _ _).1 (e a), by rw [(h i).2.1 a]; exact fun _ => rfl]
    · exact (extend_zero_eq_extend em _ _).2 e
  rw [h6]
  have h8 := fun (e : ∀ i k, u i (.inl k) = u (π i) (.inl k)) r => k (some r) fun i a =>
    ⟨not_not.1 fun o => ne_one_iff_eq.2 (congrFun ((z i).1.1 o) (.inl r)) a, (e i (.inl r)).symm.trans a⟩
  refine ⟨fun ⟨e, H⟩ i => funext ?_, fun H => ?_⟩
  · rintro (q | ⟨r, q⟩)
    · exact e i q
    by_cases a : u i (.inl (.inl r)) = 1
    · exact ((h8 e r).2 _).1 (H _).2 i a _
    · exact ((z i).2 _ _ (ne_one_iff_eq.1 a)).trans ((z _).2 _ _ ((e i _).symm.trans (ne_one_iff_eq.1 a))).symm
  · have e : ∀ i k, u i (.inl k) = u (π i) (.inl k) := fun i k => congrFun (H i) _
    exact ⟨e, fun r => ⟨(h8 e r).1, ((h8 e r).2 _).2 fun i _ _ => congrFun (H i) _⟩⟩

lemma eq_of_one_eq2 (h : EqAndInl c π) {m : J → eqAddAbbrevEqAdd x → F} (z : ∀ j, NeOneImp (c j (.inl true)) (m j)) (e : ∀ j, m j = m (π j))
    (κ : fn298 x) : one8 (fun j k => elimCondOne c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, InlTrueEqOneAnd (fun j k => elimCondOne c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k :=
  eq_of_one_eq h fun j => ⟨fun o => congrFun ((z j).1 o) _, congrFun (e j) _⟩

lemma one_eq_one_of_eq_iff (h : EqAndInl c π) {m : J → eqAddAbbrevEqAdd x → F} {σ : J → Struct49 x w → F} (z : ∀ j, NeOneImp (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔ ∀ κ : fn298 x, ∀ i j, InlTrueEqOneAnd (fun j k => elimCondOne c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  have k := fun κ : fn298 x => (eq_of_one_eq2 (L := Grid κ.2 w) h z e κ).2 fun j k => σ j (κ.1, ⟨κ.2, k⟩)
  refine ⟨fun H κ => (k κ).2 fun i _ _ => congrFun (H i) _, fun H i => funext fun p => ?_⟩
  by_cases a : m i (.inr (p.1, p.2.1)) = 1
  · exact (k _).1 (H _) i a _
  · exact (z' _ _ _ _ (ne_one_iff_eq.1 a)).trans (z' _ _ _ _ ((congrFun (e i) _).symm.trans (ne_one_iff_eq.1 a))).symm

end
end CoreLib.Counting.NSBoolImpGrid
