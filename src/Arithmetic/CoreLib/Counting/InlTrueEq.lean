module

public import Arithmetic.CoreLib.Counting.NonemptyFin

@[expose] public section

namespace CoreLib.Counting.HeightTransfer
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J ι α : Type}

lemma existsFinset_card_mul_eq {K : Type} [Fintype K] {A : ℕ} {φ : K → (ι → F) → α} (h : ∀ k, ExistsFinsetLe A (φ k)) :
    ExistsFinsetLe (card K * A) fun x k => φ k x := by
  choose s a b using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun k _ => a k), fun x y e =>
    funext fun k => b k x y fun i h => e i (mem_biUnion.2 ⟨k, mem_univ _, h⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def absEqGt : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => absEqGt r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ absEqGt r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ absEqGt r ((g r)⁻¹ j))
lemma absEq_of_absEq {r r' j} (h : r ≤ r') : absEqGt g ty r' j → absEqGt g ty r j := by
  induction h with
  | refl => exact id
  | step _ i => exact fun h => i h.1
lemma existsFinset_mul_pow_eq {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, ExistsFinsetLe 2 (ty · j)) (r j) :
    ExistsFinsetLe (2 * 6 ^ r) fun x => (ty x j, absEqGt g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact (h j).one_one2 (ExistsFinsetLe.const (A := 0) ()) fun a _ => (a, True)
  | succ r i => exact ((i j).one_one2 ((i (g r j)).one_one2 (i ((g r)⁻¹ j)) Prod.mk) fun a b => (a.1, a.2 ∧
      ¬ (a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬ (a.1 true ∧ b.2.1 false ∧ b.2.2))).mono (by omega)
variable (D : ℕ)
def eqEq9 (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def EqEqInvFalse (y : J) (r : Fin (D + 1)) : Prop := ty ((eqEq9 g D r)⁻¹ y) false ∧ absEqGt g ty r ((eqEq9 g D r)⁻¹ y) ∧ absEqGt g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma not_absEq_and_not {y r r'} (h : EqEqInvFalse g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ absEqGt g ty r' y ∧ ¬ absEqGt g ty r' ((eqEq9 g D r)⁻¹ y) := by
  have n : r.1 ≠ D := by omega
  simp only [EqEqInvFalse, eqEq9, n, ite_false] at h ⊢
  exact ⟨fun f => (absEq_of_absEq _ _ l f).2.2 ⟨h.2.2.2 n, h.1, h.2.1⟩, fun f => (absEq_of_absEq _ _ l f).2.1
    ⟨h.1, by simpa using h.2.2.2 n, by simpa using h.2.2.1⟩⟩
lemma eq581 {y y' r r'} (h : EqEqInvFalse g ty D y r) (h' : EqEqInvFalse g ty D y' r')
    (e : y = y' ∨ (eqEq9 g D r)⁻¹ y = (eqEq9 g D r')⁻¹ y') : r = r' := by
  have := not_absEq_and_not h (r' := r') (l' := r'.is_le); have := not_absEq_and_not h' (r' := r) (l' := r.is_le)
  have := h.2; have := h'.2; grind
lemma false_and_eqEq_or {j r} (l : r ≤ D) (h : ¬ absEqGt g ty r j) :
    ∃ s, ty j false ∧ EqEqInvFalse g ty D (eqEq9 g D s j) s ∨ ty j true ∧ EqEqInvFalse g ty D j s := by
  induction r with
  | zero => exact absurd trivial h
  | succ r i =>
    by_cases q : absEqGt g ty r j
    · exact ⟨⟨r, by omega⟩, by simp [EqEqInvFalse, eqEq9, (Nat.lt_of_succ_le l).ne, q, absEqGt] at h ⊢; grind⟩
    · exact i (by omega) q
end
def selMat {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose else 0

variable [Fintype J] {finAbbrevEq : Type} [Fintype finAbbrevEq] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : finAbbrevEq ↪ Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ finAbbrevEq) → F)

def InlTrueEq2 (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def Pred56 (y : J) : Prop := ∃ s, EqEqInvFalse g (InlTrueEq2 c) D y s
def predEqEqInv (y : J) : J := if h : Pred56 g D c y then (eqEq9 g D h.choose)⁻¹ y else y
def Pred50 (b : Bool) (y : J) : Prop := cond b (EqEqInvFalse g (InlTrueEq2 c) D y (.last D)) (InlTrueEq2 c y true ∧ ¬ ∃ s, EqEqInvFalse g (InlTrueEq2 c) D y s)
def eqGt13 (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def mul10 (v : J → F) (b : Bool) (y : J) : F :=
  cond b (indic (InlTrueEq2 c y true) * v y) (selMat (EqEqInvFalse g (InlTrueEq2 c) D y) fun s => v ((eqEq9 g D s)⁻¹ y))
def fn145 (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (indic (InlTrueEq2 c y true ∨ Pred50 g D c true y)) fun i => Fin.cases (motive := fun _ => F) (indic (Pred50 g D c i.1 y))
    (fun j => if Pred50 g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else mul10 g D c (eqGt13 e₄ c · j) i.1 y) i.2
def invFunPredVariable (n : ℕ) (b : Bool) (y : J) : Fin n → F := invFunEncodeLemma_prj n (fn262 (Pred50 g D c b) y)

variable {g D c}
lemma not_inlTrue_true {y} (a : InlTrueEq2 c y false) : ¬ InlTrueEq2 c y true := fun b => by simpa using a.2.symm.trans b.2
lemma inlTrue_predEq_false {y} (h : Pred56 g D c y) : InlTrueEq2 c (predEqEqInv g D c y) false := by
  simp only [predEqEqInv, dif_pos h]; exact h.choose_spec.1
lemma eq585 {y z} (h : Pred56 g D c y) (h' : Pred56 g D c z) (e : predEqEqInv g D c y = predEqEqInv g D c z) : y = z := by
  simp only [predEqEqInv, dif_pos h, dif_pos h'] at e
  rw [eq581 h.choose_spec h'.choose_spec (.inr e)] at e
  exact Equiv.injective _ e
lemma pred_and_predEq_eq {x} (h : InlTrueEq2 c x false) : ∃ y, Pred56 g D c y ∧ predEqEqInv g D c y = x := by
  obtain ⟨s, k⟩ : ∃ s, EqEqInvFalse g (InlTrueEq2 c) D (eqEq9 g D s x) s := by
    by_cases f : absEqGt g (InlTrueEq2 c) D x
    · exact ⟨.last D, by simp [EqEqInvFalse, eqEq9, h, f]⟩
    · exact (false_and_eqEq_or le_rfl f).imp fun s k => (k.resolve_right fun k => not_inlTrue_true h k.1).2
  have k' : Pred56 g D c _ := ⟨s, k⟩
  exact ⟨_, k', by rw [predEqEqInv, dif_pos k', eq581 k'.choose_spec k (.inl rfl)]; simp⟩
lemma mul_false_eq_pred (v : J → F) (y) : mul10 g D c v false y = if Pred56 g D c y then v (predEqEqInv g D c y) else 0 := by
  by_cases h : Pred56 g D c y
  · rw [if_pos h, predEqEqInv, dif_pos h]; exact dif_pos h
  · rw [if_neg h]; exact dif_neg h
lemma mul_true_eq_inlTrue (v : J → F) (y) : mul10 g D c v true y = if InlTrueEq2 c y true then v y else 0 := by
  by_cases t : InlTrueEq2 c y true <;> simp [mul10, t]
lemma pred_true_iff_pred (y) : Pred50 g D c true y ↔ Pred56 g D c y ∧ ¬ InlTrueEq2 c y true := by
  refine ⟨fun h => ⟨⟨_, h⟩, not_inlTrue_true (by simpa [eqEq9] using h.1)⟩, fun ⟨⟨s, h⟩, n⟩ => ?_⟩
  obtain rfl : s = .last D := Fin.ext (not_not.1 fun e => n (h.2.2.2 e))
  exact h
lemma pred_false_iff_inlTrue (y) : Pred50 g D c false y ↔ InlTrueEq2 c y true ∧ ¬ Pred56 g D c y := .rfl
lemma none_eq_one_iff (ν : Bool → J → Fin n → F) (y) : fn145 g D e₄ e₅ c ν y none = 1 ↔ InlTrueEq2 c y true ∨ Pred56 g D c y :=
  indic_eq_one_iff.trans (by rw [pred_true_iff_pred]; tauto)

structure InlTrueEq (c : J × (Bool ⊕ finAbbrevEq) → F) (μ : J → J) : Prop where
  eq14 : ∀ y, c (y, .inl true) = 1 → InlTrueEqOneAnd (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, InlTrueEqOneAnd (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma inlTrue2 (h : one8 fun j k => c (j, k)) : ∃ μ, InlTrueEq c μ := by
  choose! μ m1 h6 h8 using h
  exact ⟨μ, m1, h6, h8⟩

namespace InlTrueEq
variable {μ : J → J} (h : InlTrueEq c μ)
include h
lemma inlTrue {y b} (a : InlTrueEq2 c y b) : InlTrueEq2 c (μ y) !b := by
  have two : ∀ a b : F, a ≠ b → (b = 1 ↔ ¬ a = 1) := by decide
  exact ⟨(h.eq14 y a.1).2.1, by rw [two _ _ (h.role y a.1), a.2]; simp⟩
lemma inr_eq_inr_iff_eq {y b} (z) (a : InlTrueEq2 c y b) (a' : InlTrueEq2 c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔ z = μ y :=
  ⟨fun t => (h.uniq y a.1 z ⟨a.1, a'.1, t⟩).resolve_left (by rintro rfl; simpa using a.2.symm.trans a'.2),
    by rintro rfl; exact (h.eq14 y a.1).2.2⟩
lemma inv2 {y b} (a : InlTrueEq2 c y b) : μ (μ y) = y :=
  ((h.inr_eq_inr_iff_eq _ (h.inlTrue a) (by simpa)).1 fun j => ((h.inr_eq_inr_iff_eq _ a (h.inlTrue a)).2 rfl j).symm).symm
lemma le72 (b) : #{y | InlTrueEq2 c y b} ≤ #{y | InlTrueEq2 c y !b} :=
  card_le_card_of_injOn μ (fun y a => by simpa using h.inlTrue (b := b) (by simpa using a)) fun y a z a' e => by
    rw [← h.inv2 (y := y) (b := b) (by simpa using a), e, h.inv2 (b := b) (by simpa using a')]
lemma abs_pred_true_eq : #{y | Pred50 g D c true y} = #{y | Pred50 g D c false y} := by
  have a : #{y | Pred56 g D c y} = #{y | InlTrueEq2 c y false} := card_bij (fun y _ => predEqEqInv g D c y)
    (by simpa using fun y => inlTrue_predEq_false) (by simpa using fun y h z => eq585 h) (by simpa using fun y => pred_and_predEq_eq)
  have b := card_filter_add_card_filter_not (s := {y | Pred56 g D c y}) (InlTrueEq2 c · true)
  have b' := card_filter_add_card_filter_not (s := {y | InlTrueEq2 c y true}) (Pred56 g D c)
  have := h.le72 true; have := h.le72 false
  simp only [filter_filter, pred_true_iff_pred, pred_false_iff_inlTrue, and_comm (a := Pred56 g D c _) (b := InlTrueEq2 c _ true), Bool.not_true,
    Bool.not_false] at *
  omega
lemma mul_abs_pred_true {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r a ∈ B) :
    Q * #{y | Pred50 g D c true y} ≤ card J := by
  refine le_of_not_gt fun H => ?_
  obtain ⟨i, hi, x, a, b⟩ := hg _ _ H (h.abs_pred_true_eq ▸ H)
  have a : EqEqInvFalse .. := (mem_filter.1 a).2
  have b := (mem_filter.1 b).2
  simp only [EqEqInvFalse, eqEq9, Fin.val_last, ite_true] at a
  refine (absEq_of_absEq _ _ hi a.2.1).2.1 ⟨a.1, b.1, absEq_of_absEq _ _ hi.le (by_contra fun f => ?_)⟩
  obtain ⟨s, f⟩ := false_and_eqEq_or le_rfl f
  exact f.elim (fun f => not_inlTrue_true f.1 b.1) fun f => b.2 ⟨s, f.2⟩
lemma mul_none_le_eq (ν : Bool → J → Fin n → F) :
    2 * wt (fn145 g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | Pred50 g D c true y} := by
  have a : wt (fn145 g D e₄ e₅ c ν · none) ≤ _ := (card_le_card fun y h => mem_union.2
    ((indic_eq_one_iff.1 (mem_filter.1 h).2).imp (fun t => mem_filter.2 ⟨mem_univ y, t⟩)
      fun t => mem_filter.2 ⟨mem_univ y, t⟩)).trans (card_union_le {y | InlTrueEq2 c y true} {y | Pred50 g D c true y})
  have b : #{y | InlTrueEq2 c y true} + #{y | InlTrueEq2 c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => not_inlTrue_true b a)]
    exact card_le_card fun y h => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at h ⊢; exact h.elim (·.1) (·.1)
  have := h.le72 true
  simp only [Bool.not_true] at this
  omega

def PredAndEq (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ finAbbrevEq) → F) (μ : J → J) (y z : J) : Prop :=
  Pred56 g D c y ∧ z = μ (predEqEqInv g D c y) ∨ ¬ Pred56 g D c y ∧ ¬ InlTrueEq2 c z true ∧ fn262 (Pred50 g D c false) y = fn262 (Pred50 g D c true) z
lemma invFun_some_false_eq (hk : card J < 2 ^ n) {y z} (a : InlTrueEq2 c y true ∨ Pred56 g D c y) (b : InlTrueEq2 c z true ∨ Pred56 g D c z) :
    (∀ i, fn145 g D e₄ e₅ c (invFunPredVariable g D c n) y (some (false, i)) = fn145 g D e₄ e₅ c (invFunPredVariable g D c n) z (some (true, i))) ↔
      PredAndEq g D c μ y z := by
  have v : ∀ S j, encode (invFunEncodeLemma_prj n (fn262 S j)) = fn262 (J := J) S j := fun S j => encode_invFun_eq_prj ((card_le_univ _).trans_lt hk)
  simp only [PredAndEq, fn145, Option.elim, Fin.forall_fin_succ (n := t), Fin.cases_zero, Fin.cases_succ, mul_false_eq_pred, mul_true_eq_inlTrue,
    pred_true_iff_pred, pred_false_iff_inlTrue]
  have := fun k : Pred56 g D c y => h.inlTrue (inlTrue_predEq_false k)
  have := fun k : Pred56 g D c y => h.inr_eq_inr_iff_eq z (inlTrue_predEq_false k)
  by_cases p : Pred56 g D c y <;> by_cases p' : InlTrueEq2 c z true <;> simp only [p, p', or_false, false_or] at a b <;>
    simp [p, p', a, b, eqGt13, extend_zero_eq_extend, invFunPredVariable, ← funext_iff (β := fun _ : Fin n => F), ← injective_encode_eq_prj.eq_iff, v] <;> grind

theorem aux21 (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, Struct22 (fn145 g D e₄ e₅ c (invFunPredVariable g D c n)) π ∧ ∀ v : J → F,
    (∀ a b, InlTrueEqOneAnd (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, mul10 g D c v false y = mul10 g D c v true (π y) := by
  choose! π p1 p2 using fun y (a : InlTrueEq2 c y true ∨ Pred56 g D c y) =>
    show ∃ z, (InlTrueEq2 c z true ∨ Pred56 g D c z) ∧ PredAndEq g D c μ y z from by
      by_cases p : Pred56 g D c y
      · exact ⟨_, .inl (h.inlTrue (inlTrue_predEq_false p)), .inl ⟨p, rfl⟩⟩
      · obtain ⟨z, b, e⟩ := and_eq4 (S := Pred50 g D c true)
          ((lt_abs ((pred_false_iff_inlTrue y).2 ⟨by tauto, p⟩)).trans_eq h.abs_pred_true_eq.symm)
        exact ⟨z, .inr ((pred_true_iff_pred z).1 b).1, .inr ⟨p, ((pred_true_iff_pred z).1 b).2, e.symm⟩⟩
  have t1 := fun y (k : Pred56 g D c y) => h.inlTrue (inlTrue_predEq_false k)
  have x2 := fun y (k : Pred56 g D c y) => h.inv2 (inlTrue_predEq_false k)
  obtain ⟨π', hπ⟩ : ∃ π' : Equiv.Perm J, ∀ y, π' y = if InlTrueEq2 c y true ∨ Pred56 g D c y then π y else y :=
    ⟨.ofBijective (fun y => if InlTrueEq2 c y true ∨ Pred56 g D c y then π y else y)
      (Finite.injective_iff_bijective.1 fun y z h => by
        have := p1 y; have := p1 z; have := p2 y; have := p2 z
        have := eq585 (g := g) (D := D) (c := c) (y := y) (z := z)
        have := pred_false_iff_inlTrue (g := g) (D := D) (c := c) y; have := pred_false_iff_inlTrue (g := g) (D := D) (c := c) z
        have := x2 y; have := x2 z; have := aux54 (S := Pred50 g D c false) (i := y) (j := z)
        have := t1 y; have := t1 z
        unfold PredAndEq at *; grind), fun _ => rfl⟩
  refine ⟨π', ⟨fun y k => by rw [hπ, if_neg (mt (none_eq_one_iff e₄ e₅ _ y).2 k)], fun y z a b => ?_⟩, fun v => ?_⟩
  · rw [none_eq_one_iff] at a b
    have := p1 y a; have := p2 y a; have := aux54 (S := Pred50 g D c true) (i := z) (j := π y)
    have := pred_true_iff_pred (g := g) (D := D) (c := c) z; have := pred_true_iff_pred (g := g) (D := D) (c := c) (π y)
    rw [h.invFun_some_false_eq e₄ e₅ hk a b, hπ, if_pos a]; unfold PredAndEq at *; grind
  simp only [mul_false_eq_pred, mul_true_eq_inlTrue, hπ]
  refine ⟨fun H y => ?_, fun H y z t => ?_⟩
  · have := p2 y; have := t1 y; have := fun k : Pred56 g D c y => H _ _ (h.eq14 _ (inlTrue_predEq_false k).1)
    unfold PredAndEq at *; grind
  have k : ∀ y, InlTrueEq2 c y false → v y = v (μ y) := fun y t => by
    obtain ⟨y, t', rfl⟩ := pred_and_predEq_eq (g := g) (D := D) t
    have := p2 y; have := t1 y t'; have := H y
    unfold PredAndEq at *; grind
  rcases h.uniq y t.1 z t with rfl | rfl
  · rfl
  by_cases b : c (y, .inl false) = 1
  · rw [k _ (h.inlTrue (b := true) ⟨t.1, by simp [b]⟩), h.inv2 (b := true) ⟨t.1, by simp [b]⟩]
  · exact k y ⟨t.1, by simp [b]⟩
end InlTrueEq

end
end CoreLib.Counting.HeightTransfer
