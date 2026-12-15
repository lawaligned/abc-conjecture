module

public import Arithmetic.CoreLib.Counting.FalseTrueLemma

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace NSAnd2
variable {n J z : ℕ}

def eq41 (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev fn291 (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def condSubLemma (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma enc_dec_eq {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => aux24 n ((eq41 l).symm y), fun a => eq41 l fun r => a (r.castLE h), fun y => ?_,
    fun y r hr => dif_neg hr, fun a ha => funext fun r => ?_⟩
  · simp [aux24]
  · by_cases hr : r < l
    · simp [aux24, hr]
    · simp [aux24, hr, ha r hr]

def indicExistsEq (n p : ℕ) (ch : Option Bool) (e : fn291 n) : F := indic (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < condSubLemma n p b)
def indicEqNone (n : ℕ) (ch : Option Bool) (e : fn291 n) : F := indic (ch = none ∧ ∃ k, e.1 = .inr k)

lemma indicExists_some_le_condSub (p : ℕ) (b : Bool) : wt (indicExistsEq n p (some b)) ≤ condSubLemma n p b := by
  refine (card_le_card_of_injOn (t := range (condSubLemma n p b)) (fun e => e.2.1) (fun e he => ?_)
    fun e he e' x2 k => ?_).trans_eq (card_range _)
  · obtain ⟨_, ⟨⟩, -, k⟩ := (@indic_eq_one_iff Val.fn283 _).1 (mem_filter.1 he).2
    exact mem_range.2 k
  · obtain ⟨_, ⟨⟩, h6, -⟩ := (@indic_eq_one_iff Val.fn283 _).1 (mem_filter.1 he).2
    obtain ⟨_, ⟨⟩, h8, -⟩ := (@indic_eq_one_iff Val.fn283 _).1 (mem_filter.1 x2).2
    exact Prod.ext (h6.trans h8.symm) (Fin.ext k)
lemma indicExists_none_eq_zero (p : ℕ) : wt (indicExistsEq n p none) = 0 := by simp [wt, indicExistsEq]
lemma indicEq_some_eq_zero (b : Bool) : wt (indicEqNone n (some b)) = 0 := by simp [wt, indicEqNone]
lemma indicEq_none_le_mul : wt (indicEqNone n none) ≤ 4 * n := by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 4 × Fin n))) (fun e => (e.1.elim (fun _ => 0) id, e.2))
    (fun e he => mem_univ _) fun e he e' x2 k => ?_).trans_eq (by simp)
  obtain ⟨-, a, h6⟩ := (@indic_eq_one_iff Val.fn283 _).1 (mem_filter.1 he).2
  obtain ⟨-, b, h8⟩ := (@indic_eq_one_iff Val.fn283 _).1 (mem_filter.1 x2).2
  simp only [h6, h8, Sum.elim_inr, id, Prod.mk.injEq] at k
  exact Prod.ext (by rw [h6, h8, k.1]) k.2

lemma indic_pred_indicExists_mul {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : ExistsImpFin (NS3 := fun _ => X) fn192 ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (fn291 n → F) → SignType, ∀ x, (t x : GroupRing) =
      ∑ d : Fin 4 → fn291 n → F, indic (Pred29 (indicExistsEq n p) d) * ∏ v, (T v (x v) (d v) : GroupRing) := by
  obtain ⟨A, h1, h2⟩ := h
  generalize hl : (![p, p, n - p, n - p] : Fin 4 → ℕ) = ld at A h1 h2
  have h10 : ∀ s, ld s = condSubLemma n p (falseTrueLemma s) := fun s => by subst hl; fin_cases s <;> rfl
  choose enc dec e1 e2 x3 using fun s => enc_dec_eq (n := n) (l := ld s) (by
    rw [h10]; cases falseTrueLemma s <;> simp [condSubLemma, hp])
  let eq_gt_aux_sumMul : fn291 n → Prop := fun e => ∀ b, e.1 = .inl b → ¬ e.2 < condSubLemma n p b
  let H : ((s : Fin 4) → Fin (2 ^ ld s)) → Fin 4 → Fin n → F := fun y s => enc s (y s)
  refine ⟨fun v x d => if ∀ e, eq_gt_aux_sumMul e → d e = 0 then A v x fun s => dec s fun r => d (.inl (falseTrueLemma s), r) else 0,
    fun x => ?_⟩
  rw [show (t x : GroupRing) = ∑ y : (s : Fin 4) → Fin (2 ^ ld s), ∏ v, (A v (x v) y : GroupRing) by
    rw [h2]; push_cast; congr!]
  refine Fintype.sum_of_injective (fun y v e => e.1.elim (fun b => H y (condZeroOne v b) e.2) fun _ => 0)
    (fun y y' k => funext fun s => ?_) _ _ (fun d hd => ?_) fun y => ?_
  · have : H y s = H y' s := funext fun r => by
      simpa only [Sum.elim_inl, condZero_falseTrue_eq] using congrFun₂ k (fn243 s) (.inl (falseTrueLemma s), r)
    rw [← e1 s (y s), ← e1 s (y' s)]
    exact congrArg (dec s) this
  · by_contra h9
    have hc := aux517 (left_ne_zero_of_mul h9)
    have hz : ∀ v e, eq_gt_aux_sumMul e → d v e = 0 := fun v => by
      by_contra k
      exact prod_ne_zero_iff.1 (right_ne_zero_of_mul h9) v (mem_univ _) (by beta_reduce; rw [if_neg k]; rfl)
    refine hd ⟨fun s => dec s fun r => d (fn243 s) (.inl (falseTrueLemma s), r), funext₂ fun v e => ?_⟩
    rcases e with ⟨b | k, r⟩
    swap
    · exact (hz v _ (by rintro _ ⟨⟩)).symm
    have k : ∀ s, H (fun s => dec s fun r => d (fn243 s) (.inl (falseTrueLemma s), r)) s = fun r => d (fn243 s) (.inl (falseTrueLemma s), r) :=
      fun s => x3 s _ fun r hr => hz _ _ (by rintro _ ⟨⟩; rwa [← h10])
    simp only [Sum.elim_inl, k, falseTrue_condZero_eq]
    by_cases hr : r < condSubLemma n p b
    · refine hc (some b) _ (indic_eq_one ⟨b, rfl, rfl, hr⟩) _ _ ?_
      have := condZero_falseTrue_eq (condZeroOne v b)
      rwa [falseTrue_condZero_eq] at this
    · rw [hz _ _ (by rintro _ ⟨⟩; exact hr), hz _ _ (by rintro _ ⟨⟩; exact hr)]
  · rw [indic_eq_one, one_mul]
    · refine prod_congr rfl fun v _ => ?_
      beta_reduce
      rw [if_pos, h1 v (x v) y fun s => dec s fun r => H y (condZeroOne v (falseTrueLemma s)) r]
      · rfl
      · intro s hs
        rw [(by decide : ∀ v s, (∃ b, fn192 s b = v) → condZeroOne v (falseTrueLemma s) = s) v s hs]
        exact (e1 ..).symm
      · rintro ⟨b | k, r⟩ hd
        exacts [e2 _ _ r (by rw [h10, falseTrue_condZero_eq]; exact hd b rfl), rfl]
    · rintro ch ⟨a, r⟩ hm v v' hl
      obtain ⟨b, rfl, rfl, -⟩ := (@indic_eq_one_iff Val.fn283 _).1 hm
      exact congrArg (H y · r) hl

def inlEqZero (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : fn291 n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma indic_pred_indicEq_mul (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → fn291 n → F, indic (Pred29 (indicEqNone n) d) * ∏ v, mono i (inlEqZero f v (x v) (d v)) = mono i (f x) := by
  rw [Fintype.sum_eq_single (fun _ e => e.1.elim (fun _ => 0) fun k => x k e.2) fun d hd => ?_]
  · rw [indic_eq_one, one_mul]
    · simp [inlEqZero, Fin.prod_univ_four, mono_zero_eq_groupRing]
    · exact fun _ _ _ _ _ _ => rfl
  · by_contra h9
    have hc := aux517 (left_ne_zero_of_mul h9)
    have hz := fun v => prod_ne_zero_iff.1 (right_ne_zero_of_mul h9) v (mem_univ _)
    simp only [inlEqZero, mono_zero_eq_indic] at hz
    refine hd (funext₂ fun v e => ?_)
    rcases e with ⟨b | k, r⟩
    · exact (aux517 (left_ne_zero_of_mul (hz v))).1 b r
    · exact (hc none _ (indic_eq_one ⟨rfl, k, rfl⟩) v k trivial).trans ((aux517 (left_ne_zero_of_mul (hz k))).2 r)

def elimEqGtIndicExists (st : finOptionFin J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => indic (∃ a, st = .inr (some (c, a)))) fun b => cond b (indic (∃ j, st = .inl j)) (indic (st = .inr none))
def ElimLeEq (κ : ℕ) (s : Tri) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma elimLe_eq_gt_elimEq {α1 : Type} [Fintype α1] (κ : ℕ) (s : Tri) (st : α1 → finOptionFin J z) :
    (∀ k, ElimLeEq κ s k (wt fun b => elimEqGtIndicExists (st b) k)) ↔ Pred27 κ s st := by
  have h1 : ∀ c, (wt fun b => elimEqGtIndicExists (st b) (.inl c)) = fn180 st c := fun c => by
    simp only [wt, fn180, elimEqGtIndicExists, Sum.elim_inl, @indic_eq_one_iff Val.fn283]
  have h2 : (wt fun b => elimEqGtIndicExists (st b) (.inr false)) = 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [wt, elimEqGtIndicExists, @indic_eq_one_iff Val.fn283]
  have h3 : (wt fun b => elimEqGtIndicExists (st b) (.inr true)) = 0 ↔ ∀ b j, st b ≠ .inl j := by
    simp [wt, elimEqGtIndicExists, @indic_eq_one_iff Val.fn283]
  rcases s with _ | _ | _ <;>
    simp only [ElimLeEq, Pred27, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, h1, Option.elim, cond, Sum.elim_inl,
      Sum.elim_inr, h2, h3] <;> simp <;> tauto

lemma abs_isRight_le_mul {α1 : Type} [Fintype α1] {κ : ℕ} {st : α1 → finOptionFin J z} (h : Pred27 κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (card_le_card (t := univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
    univ.filter fun b => ∃ k, st b = .inr (some (1, k))) fun b hb => ?_).trans
    ((card_union_le _ _).trans (by unfold fn180 at h3 h4; omega))
  have h5 : ¬ ∃ k, st b = .inr (some (2, k)) := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 h2) (mem_univ b)
  have h10 := h1 b
  simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
  rcases e : st b with j | _ | ⟨c, k⟩
  · simp [e] at hb
  · exact absurd e h10
  · fin_cases c <;> simp_all

theorem aux304 {B : Struct4 (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, ExistsImpFin (NS3 := fun _ => Fin (2 ^ n)) fn192 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : ImpImp4 (finOptionFin J z) (fn291 n) (Fin 3 ⊕ Bool) (Fin n), S.flag = elimEqGtIndicExists ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => eq41 n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hw using hG
  choose T hT using fun j => indic_pred_indicExists_mul (hp j) (hw j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o x =>
    o.elim (if I fun v => eq41 n (x v) then (1, 0) else (0, 0)) fun d => B.fn67 lo hi d.1 d.2 fun v => eq41 n (x v)
  have hf : ∀ o x, |(f o x).2| ≤ R := by
    rintro (_ | ⟨c, k⟩) x
    · simp only [f, Option.elim]
      split_ifs <;> simp
    · have := k.2
      fin_cases c <;> simp [f, Struct4.fn67, abs_le] <;> omega
  refine ⟨⟨Sum.elim (fun j => indicExistsEq n (p j)) fun _ => indicEqNone n, elimEqGtIndicExists, fun v => Sum.elim
    (fun j x d => (T j v (eq41 n x) d, if v = 0 then -B.h j else 0)) fun o => inlEqZero (f o) v⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rintro i (j | o) x
    · simp only [ImpImp4.term, Struct4.term, Sum.elim_inl, hT, sum_mul, mul_assoc]
      refine sum_congr rfl fun d _ => congrArg _ ?_
      simp only [aux521 i (T ..), prod_mul_distrib]
      simp [Fin.prod_univ_four, mono_zero_eq_groupRing]
    · refine (indic_pred_indicEq_mul i (f o) x).trans ?_
      rcases o with _ | d
      · exact (mono_zero_eq_indic ..).trans (by rw [mono_zero_eq_groupRing]; exact mul_one _)
      · rfl
  · rintro (j | o)
    · have := hp j
      exact (add_le_add (indicExists_some_le_condSub _ false) (indicExists_some_le_condSub _ true)).trans (by simp only [condSubLemma, cond]; omega)
    · simp [indicEq_some_eq_zero]
  · rintro (j | o)
    · exact (indicExists_none_eq_zero _).le
    · exact indicEq_none_le_mul
  · rintro v (j | o) x d
    · have := hB.1 j
      simp only [Sum.elim_inl]
      split_ifs
      · rw [abs_le]; omega
      · simp
    · simp only [Sum.elim_inr, inlEqZero]
      split_ifs
      exacts [hf _ _, by simp, by simp]

end NSAnd2
end
end CoreLib.Counting
