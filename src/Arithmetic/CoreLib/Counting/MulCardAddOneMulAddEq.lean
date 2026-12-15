module

public import Arithmetic.CoreLib.Counting.IndicEqOneIff

@[expose] public section

namespace CoreLib.Counting.Struct53
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.fn283

def fn35 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def And4 (a κ n : ℕ) : Prop := fn35 a κ ≤ n ∧ n < fn35 a (κ + 1)

variable {a j k n κ w : ℕ}

lemma And4.le (h : And4 a κ n) : n ≤ 2 ^ κ * a := Nat.le_of_lt_succ h.2

lemma and18 (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), And4 a κ n := by
  have ex : ∃ κ, n < fn35 a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec ex⟩
  show fn35 a (Nat.find ex) ≤ n
  rcases e : Nat.find ex with _ | κ
  · exact Nat.zero_le _
  · exact not_lt.1 (Nat.find_min ex (by omega))

lemma lt_pow_add_one (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : fn35 a κ < 2 ^ (j + k + 1 + 1) := by
  rcases κ with _ | κ
  · exact Nat.two_pow_pos _
  · have h1 : 2 ^ κ * a ≤ 2 ^ j * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) ha
    have h2 : 0 < 2 ^ j * 2 ^ k := by positivity
    show 2 ^ κ * a + 1 < _
    rw [pow_succ, pow_succ, pow_add]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma eq_sum_eq_one (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma pow_mul_eq_gt {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (indic (And4 a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  rcases κ with _ | κ
  · have : wt (fun p : G × Q => (indic (And4 a 0 (wt fun i => S (p.1, p.2, i))) : F)) ≤ card G * card Q :=
      (card_le_univ _).trans (by simp)
    omega
  have key : wt (fun p : G × Q => (indic (And4 a (κ + 1) (wt fun i => S (p.1, p.2, i))) : F)) * (2 ^ κ * a) ≤ wt S := by
    rw [eq_sum_eq_one S, wt, card_filter, sum_mul]
    refine sum_le_sum fun p _ => ?_
    split_ifs with c
    · rw [one_mul]; exact Nat.le_of_succ_le (indic_eq_one_iff.1 c).1
    · simp
  refine Nat.le_of_mul_le_mul_left ?_ a0
  rw [pow_succ]; nlinarith

lemma mul_card_add_one6 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, Unary (act · i)) (ho : Unary o)
    (tendstoAtTop : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    fn163 (20 * (card J + 1) * (w + 1)) fun x => indic (o x = indic (wt (act x) < n)) := by
  have v : ∀ t, Unary fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => Unary.aux45 _
  have hc : ∀ (p : J → Prop) t, encode (invFunEncodeLemma_prj (w + 1) (fn82 p t)) = fn82 p t := fun p t =>
    encode_invFun_eq_prj ((card_le_univ _).trans_lt tendstoAtTop)
  have hw : ∀ x, wt (act x) = fn82 (act x · = 1) (card J) := fun x => by rw [card_eq_abs, wt]; congr
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (card_add_one_mul (fun j => (ha j).eq_gt_eq_gt2 Sum.inl) fun t k => v (t, k))
    (Counting.NS181.mul_add_one_eq4 (w + 1) (fun k => v (.last _, k)) (fun k => Unary.const (invFunEncodeLemma_prj (w + 1) n k))
      (Unary.const 0) (ho.eq_gt_eq_gt2 Sum.inl))) (fun x p => invFunEncodeLemma_prj (w + 1) (fn82 (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, encode_invFun_eq_prj hn, eq_indic_iff_eq, hw]
  refine ⟨fun h => ⟨funext fun p => congrFun (injective_encode_eq_prj ((h.1 p.1).trans (hc _ _).symm)) p.2, ?_⟩, ?_⟩
  · have := h.2
    rwa [h.1 (.last _)] at this
  · rintro ⟨rfl, h⟩
    refine ⟨fun t => hc (act x · = 1) t, ?_⟩
    exact h.trans (by rw [← hc (act x · = 1) (card J)]; rfl)

lemma mul_card_add_one_mul_add_eq {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, Unary (act · i)) (ho : Unary o)
    (tendstoAtTop : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    fn163 (50 * (card J + 1) * (j + k + 2)) fun x => indic (o x = indic (And4 a κ (wt (act x)))) := by
  have v : ∀ t, Unary fun x : ι ⊕ Bool → F => x (.inr t) := fun t => Unary.aux45 _
  have hJ' : card J < 2 ^ (j + k + 1 + 1) :=
    lt_trans (Nat.lt_succ_of_le tendstoAtTop) (lt_pow_add_one (κ := j + 1) le_rfl hk)
  refine aux523 (card_add_eq_gt (add_eq_gt_indic (add_eq_gt_indic
    (mul_card_add_one6 (fun i => (ha i).eq_gt_eq_gt2 Sum.inl) (v false) hJ' (lt_pow_add_one (κ := κ) (by omega) hk))
    (mul_card_add_one6 (fun i => (ha i).eq_gt_eq_gt2 Sum.inl) (v true) hJ' (lt_pow_add_one (κ := κ + 1) (by omega) hk)))
    (one_eq_gt_indic (ho.eq_gt_eq_gt2 Sum.inl) (v false) (v true) fun o p q => o = 1 ↔ p ≠ 1 ∧ q = 1))
    (fun x b => indic (wt (act x) < fn35 a (cond b (κ + 1) κ))) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * (j + k))])
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Bool.forall_bool, cond]
  refine and_congr_right fun h => ?_
  rw [h.1, h.2, eq_indic_iff_eq, ne_eq, indic_eq_one_iff, indic_eq_one_iff, not_lt, And4]

end

end
end CoreLib.Counting.Struct53
