module

public import Arithmetic.CoreLib.Counting.IndicEqOneIff

@[expose] public section

namespace CoreLib.Counting.NSLatticeSystem
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
attribute [local instance] Val.fn283

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def LatticeSystem (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → GroupRing, DefStructImp s Φ ∧ ∀ x, P x → Φ x = indic (q x)

lemma LatticeSystem.ofData (h : DefStructImp s fun x => indic (p x)) (e : ∀ x, P x → (p x ↔ q x)) : LatticeSystem P s q :=
  ⟨_, h, fun x hx => indic_eq_indic (e x hx)⟩

lemma LatticeSystem.mono (h : LatticeSystem P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : LatticeSystem P' s' q' :=
  let ⟨Φ, h1, h2⟩ := h
  ⟨Φ, aux523 h1 hs, fun x hx => (h2 x (hP x hx)).trans (indic_eq_indic (e x hx))⟩

lemma LatticeSystem.eq_gt_and (h : LatticeSystem P s p) (h' : LatticeSystem (fun x => P x ∧ p x) s' q) : LatticeSystem P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, h1, h2⟩ := h
  obtain ⟨Ψ, x2, h6⟩ := h'
  refine ⟨_, h1.mul x2, fun x hx => ?_⟩
  rw [h2 x hx, indic_and_eq_indic_mul_indic]
  by_cases hp : p x
  · rw [h6 x ⟨hx, hp⟩]
  · simp [hp]

lemma LatticeSystem.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : LatticeSystem (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : LatticeSystem P (card B + s) q := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, elim_of_card_add h1, fun x hx => ?_⟩
  rw [← Counting.NS181.sum_indic_eq_indic (f x) fun b => e x b hx]
  exact sum_congr rfl fun b _ => h2 _ hx

lemma defStruct_mul_add_eq (h : DefStructImp s fun x => indic (P x)) {o : (ι → F) → F} (ho : Unary o) :
    DefStructImp (10 * s + 2) fun x => indic (o x = indic (P x)) := by
  have v : Unary fun z : ι ⊕ Unit → F => z (.inr ()) := .aux45 _
  refine aux524 (aux523 (elim_of_card_add ((fn163.val (ho.eq_gt_eq_gt2 Sum.inl) v v fun a b _ =>
    if a = 1 then indic (b = 1) else if b = 1 then -1 else 1).mul (impGroup2 _ _ _ _ v (eq_gt_eq_gt11 h Sum.inl))))
    (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
  rcases eq_zero_or_eq_one (o x) with a | a <;> by_cases b : P x <;> simp [a, b]

lemma struct67 {g : (ι → F) → κ → F} (h : Struct69 s g) (hs : s ≤ s') : Struct69 s' g := aux523 h hs

lemma LatticeSystem.fn20 [Fintype κ] {g : (ι → F) → κ → F} (hP : DefStructImp s fun x => indic (P x))
    (h : LatticeSystem (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    Struct69 (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Φ, h1, h2⟩ := h
  have v : Unary fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := .aux45 _
  refine aux524 (aux523 (elim_of_card_add ((defStruct_mul_add_eq (eq_gt_eq_gt11 hP fun i => Sum.inl (Sum.inl i)) v).mul
    (mul_add_mul_eq_gt_eq_one v (eq_gt_eq_gt11 h1 Sum.inl) (card_eq_gt_indic_eq (fun k => Unary.aux45 (Sum.inl (Sum.inr k))) (g := fun _ => 0)
    fun _ => .const 0)))) (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Sum.elim_inl, Sum.elim_inr, Equiv.funUnique_symm_apply, uniqueElim_const, sum_indic_eq_mul_eq2]
  by_cases b : P fun i => x (.inl i)
  · simp [b, h2 x b]
  · simp [b]

variable {X finAbbrevEq Kv : Type}

def Pred34 (T : X → finAbbrevEq → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace Pred34
variable {T : X → finAbbrevEq → F} {r : X → F} {φ : X → X} (h : Pred34 T r φ)
include h
lemma eq571 (x : X) : φ (φ x) = x :=
  have k := (h x _).2 rfl
  ((h _ x).1 ⟨k.1.symm, k.2.symm⟩).symm
lemma ne12 (x : X) : φ x ≠ x := fun e => ((h x x).2 e.symm).2 rfl
lemma statement_eq {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have k := (h y _).2 rfl
  rw [← h.eq571 y, (h x _).1 ⟨a.trans k.1, b ▸ k.2⟩, h.eq571]
end Pred34

lemma latticeSystem_eq_gt_pred_mul_card_mul [Fintype X] [Fintype finAbbrevEq] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → finAbbrevEq → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, Unary (T · z k)) (hr : ∀ z, Unary (r · z))
    (fn94 : ∀ z k, Unary (v · z k)) (ho : ∀ z k, Unary (o · z k)) (φ : (ι → F) → X → X) :
    LatticeSystem (fun x => Pred34 (T x) (r x) (φ x)) (2000 * card X * (card finAbbrevEq + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  refine LatticeSystem.ofData (aux523 (fintypeTag2 ι (X × Bool) (Option finAbbrevEq) Kv (w + 1)
    (fun x z k => k.elim (r x z.1 + cond z.2 1 0) (T x z.1)) (fun x z => cond z.2 (o x z.1) (v x z.1))
    (by simp [pow_succ]; omega) ?_ ?_) (by simp; ring_nf; omega)) fun x h => ?_
  · rintro z (_ | k)
    exacts [(hr z.1).map (· + cond z.2 1 0), hT _ _]
  · rintro ⟨z, _ | _⟩ k
    exacts [fn94 _ _, ho _ _]
  have flip : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  have flip' : ∀ a b : F, a = b + 1 ↔ a ≠ b := by decide
  have tag : ∀ (a b : F) (t u : finAbbrevEq → F),
      ((fun k : Option finAbbrevEq => k.elim a t) = fun k => k.elim b u) ↔ t = u ∧ a = b := fun a b t u => by
    simp only [funext_iff, Option.forall, Option.elim, and_comm]
  simp only [tag, Prod.forall, Bool.forall_bool, cond, add_zero, add_left_inj]
  simp only [flip, flip', h _ _]
  refine ⟨fun H z => ((H z).2 _).1 rfl, fun H z => ⟨fun y => ⟨fun e => ?_, fun e => ?_⟩, fun y => ⟨fun e => ?_,
    fun e => ?_⟩⟩⟩
  · rw [h.statement_eq e.1 e.2]
  · rw [H, e, h.eq571]
  · rw [H, e]
  · rw [h.statement_eq e.1 e.2]

end
end CoreLib.Counting.NSLatticeSystem
