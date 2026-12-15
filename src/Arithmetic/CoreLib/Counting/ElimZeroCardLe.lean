module

public import Arithmetic.CoreLib.Counting.FinOptionFin
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic

@[expose] public section

namespace CoreLib.Counting.NSElimZeroCard
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev bool2 := Fin 3 ⊕ Bool
abbrev fail {bool : Type} : bool2 ⊕ bool := .inl (.inr true)

variable {J z κ : ℕ} {α1 bool : Type} [Fintype α1] [Fintype bool]

def fn236 (st : finOptionFin J z) (f : bool2) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def lemma2 (nm : finOptionFin J z ↪ (bool → F)) (st : finOptionFin J z) : bool2 ⊕ bool → F := Sum.elim (fun f => indic (fn236 st f)) (nm st)

lemma lemma_injective (nm : finOptionFin J z ↪ (bool → F)) : (lemma2 nm).Injective := fun a b h =>
  nm.injective (funext fun i => congrFun h (.inr i))
lemma lemma_inl_eq_one (nm : finOptionFin J z ↪ (bool → F)) (st : finOptionFin J z) (f : bool2) : lemma2 nm st (.inl f) = 1 ↔ fn236 st f :=
  @indic_eq_one_iff Val.fn283 _

def fn50 (c : α1 → bool2 ⊕ bool → F) (f : bool2) : ℕ := #{b | c b (.inl f) = 1}
def elimZeroEq2 (κ m : ℕ) (s : Tri) (f : bool2) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def elimZeroEqGtCond (κ m : ℕ) (s : Tri) (f : bool2) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def ElimZeroCardLe (κ : ℕ) (s : Tri) (c : α1 → bool2 ⊕ bool → F) : Prop :=
  ∀ f, elimZeroEq2 κ (card α1) s f ≤ fn50 c f ∧ fn50 c f ≤ elimZeroEqGtCond κ (card α1) s f

lemma ElimZeroCardLe.abs_fail_eq_one {c : α1 → bool2 ⊕ bool → F} (h : ElimZeroCardLe κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma le_card2 (c : α1 → bool2 ⊕ bool → F) (f : bool2) : fn50 c f ≤ card α1 := card_le_univ _

lemma elimZero_eq_gt_lemma (nm : finOptionFin J z ↪ (bool → F)) (s : Tri) (st : α1 → finOptionFin J z) :
    ElimZeroCardLe κ s (fun b => lemma2 nm (st b)) ↔ Pred27 κ s st := by
  have e1 : ∀ c, fn50 (fun b => lemma2 nm (st b)) (.inl c) = fn180 st c := fun c => by
    simp only [fn50, fn180, lemma_inl_eq_one]; convert rfl; rfl
  have e2 : fn50 (fun b => lemma2 nm (st b)) (.inr false) ≤ 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [fn50, lemma_inl_eq_one, fn236]
  have h8 : card α1 ≤ fn50 (fun b => lemma2 nm (st b)) (.inr true) ↔ ∀ b j, st b ≠ .inl j := by
    rw [(le_card2 _ _).ge_iff_eq, fn50, ← card_univ, card_filter_eq_iff]
    simp [lemma_inl_eq_one, fn236]
  have h9 : (∀ b, st b ≠ .inr none) → fn180 st 2 = 0 →
      fn50 (fun b => lemma2 nm (st b)) (.inr true) ≤ fn180 st 0 + fn180 st 1 := fun h h2 => by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [fn180, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, not_exists] at h2
    simp only [lemma_inl_eq_one, mem_filter, mem_univ, true_and, fn236, Sum.elim_inr, cond, mem_union] at hb ⊢
    rcases e : st b with j | _ | ⟨c, k⟩
    · exact absurd e (hb j)
    · exact absurd e (h b)
    · fin_cases c
      exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩, absurd e (h2 k)]
  have l := le_card2 fun b => lemma2 nm (st b)
  have relAlgDef := l (.inl 0); have l1 := l (.inl 1); have field51 := l (.inl 2)
  have addOneMulAddField := l (.inr true); have mulLogAddOneMul := l (.inr false)
  rw [e1] at relAlgDef l1 field51
  rcases s with _ | _ | _ <;>
    simp only [ElimZeroCardLe, Pred27, elimZeroEq2, elimZeroEqGtCond, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, Option.elim, cond,
      Sum.elim_inl, Sum.elim_inr, e1, e2, h8, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      IsEmpty.forall_iff, zero_le, true_and, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · refine ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, ?_⟩⟩
    have := h9 h.1 h.2.1
    omega
  · exact ⟨fun h => ⟨h.2.2.1, by omega⟩, fun h => ⟨by omega, mulLogAddOneMul, h.1, addOneMulAddField⟩⟩
  · exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, addOneMulAddField⟩⟩

lemma finOption_indic_pred_mul (nm : finOptionFin J z ↪ (bool → F)) (s : Tri) (T : α1 → (bool2 ⊕ bool → F) → GroupRing)
    (hT : ∀ b c, (¬ ∃ st, lemma2 nm st = c) → T b c = 0) :
    ∑ c : α1 → bool2 ⊕ bool → F, indic (ElimZeroCardLe κ s c) * ∏ b, T b (c b) =
      ∑ st : α1 → finOptionFin J z, indic (Pred27 κ s st) * ∏ b, T b (lemma2 nm (st b)) := by
  refine (Fintype.sum_of_injective (fun (st : α1 → finOptionFin J z) b => lemma2 nm (st b))
    (fun a b h => funext fun i => lemma_injective nm (congrFun h i)) _ _ (fun c hc => ?_) fun st => ?_).symm
  · by_contra h6
    have : ∀ b, ∃ st, lemma2 nm st = c b := fun b => by
      by_contra h
      exact h6 (by rw [prod_eq_zero (mem_univ b) (hT b _ h), mul_zero])
    choose st hst using this
    exact hc ⟨st, funext hst⟩
  · rw [indic_eq_indic (elimZero_eq_gt_lemma nm s st)]

variable [Val] {ι : Type} [Nonempty ι]

lemma mul_card_add_one5 {w : ℕ} {act : (ι → F) → α1 → F} (ha : ∀ j, Unary (act · j)) (hw : card α1 < 2 ^ (w + 1))
    (lo hi : ℕ) : fn163 (40 * (card α1 + 1) * (w + 1)) fun x =>
      indic (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hlo : lo ≤ card α1
  · refine (add_eq_gt_indic (mul_card_add_one7 (n := card α1 - lo) (fun j => (ha j).map (· + 1)) hw (by omega))
      (mul_card_add_one7 (n := min hi (card α1)) ha hw (by omega))).mono (le_of_eq (by ring)) fun x => indic_eq_indic ?_
    have h1 := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    have h2 : #{b | act x b + 1 = 1} = #{b | ¬ act x b = 1} := by
      congr 1; ext b; rcases eq_zero_or_eq_one (act x b) with h | h <;> simp [h]
    have h3 : ∀ a : α1 → F, fn82 (a · = 1) (card α1) = #{b | a b = 1} := fun a => by rw [card_eq_abs]; convert rfl
    rw [h3, h3, h2]
    rw [card_univ] at h1
    omega
  · refine (one_eq_gt_indic (Unary.const 0) (Unary.const 0) (Unary.const 0) fun _ _ _ => False).mono
      (Nat.mul_pos (by omega) (by omega)) fun x => indic_eq_indic ⟨False.elim, fun h => ?_⟩
    exact hlo (h.1.trans (card_le_univ _))

lemma mul_card_add_one3 {w : ℕ} {c : (ι → F) → α1 → bool2 ⊕ bool → F} (hc : ∀ j k, Unary (c · j k)) (hw : card α1 < 2 ^ (w + 1))
    (s : Tri) : fn163 (200 * (card α1 + 1) * (w + 1)) fun x => indic (ElimZeroCardLe κ s (c x)) :=
  aux523 (card_mul_eq_gt fun f : bool2 => mul_card_add_one5 (fun j => hc j (.inl f)) hw _ _) (le_of_eq (by simp; ring))

omit [Val] [Nonempty ι] in
lemma one_eq_gt_mono {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.Struct57 j φ → ∀ t, fn163 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ : Nonempty (T ⊕ A ↪ Fin a) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let selMat : T → T → F := fun t => Pi.single t 1
  have hs : selMat.Injective := fun t t' h => by
    by_contra h6
    simpa [selMat, h6] using congrFun h t
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun v => ψ (Function.invFun selMat fun t => v (.inl t)) fun k => v (.inr k)
  refine ⟨fun v => ψ' fun k => v (e k), fun v => ⟨_, _, rfl⟩, fun V j ⟨t₀, e', h1, h2⟩ t => ?_⟩
  have hV : V.Struct57 j ψ' := ⟨t₀, e.trans e', h1, h2⟩
  refine aux524 (fn163.eq10 hV (g := fun u => Sum.elim (selMat t) u) ?_) fun u => ?_
  · rintro (k | k); exacts [Unary.const _, Unary.aux45 _]
  · simp only [ψ', Sum.elim_inl, Sum.elim_inr]
    rw [Function.leftInverse_invFun hs t]

end
end CoreLib.Counting.NSElimZeroCard
