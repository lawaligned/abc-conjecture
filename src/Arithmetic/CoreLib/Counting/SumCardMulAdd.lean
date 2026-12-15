module

public import Arithmetic.CoreLib.Counting.EqGtSumIndic

@[expose] public section

namespace CoreLib.Counting.NSBoolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {J finAbbrevEq T T' : Type} [Fintype J] [Fintype finAbbrevEq] [Fintype T] [Fintype T']
  {A : boolImpGrid x w} (fn205 : finAddBool J finAbbrevEq T x w) (actOnTheoremStruct : finAbbrevEq ↪ T) (em : eqAddAbbrevEqAdd x ↪ Fin w) (e : (Option (eq_add x) ⊕ fn298 x) ⊕ T ↪ T')

def FinAddBool : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ finAbbrevEq) → F), one8 (fun j k => c (j, k)) →
  ∀ z y, fn205 κ (Sum.elim (Sum.elim c z) y) * eqGt12 y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * boolAbsOneInlTrue y b

lemma le_mul_eq_gt {c : J → Bool ⊕ finAbbrevEq → F} {π : J → J} (h : EqAndInl c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  have k' : ∀ a b : F, a ≠ b → a ≠ 1 → b = 1 := by decide
  have := card_filter_add_card_filter_not (s := univ.filter (b · = 1)) (c · (.inl false) = 1)
  have : #{j | b j = 1 ∧ ¬ c j (.inl false) = 1} ≤ #{j | b j = 1 ∧ c j (.inl false) = 1} := by
    refine card_le_card_of_injOn π (fun j o => ?_) fun i _ j _ o => by rw [← (h i).1, o, (h j).1]
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at o ⊢
    exact ⟨e j ▸ o.1, k' _ _ ((h j).2.2 (not_not.1 fun n => ne_one_iff_eq.2 (z j n) o.1)).1 o.2⟩
  simp only [wt, k, filter_filter] at *
  omega

variable {fn205} {c : J → Bool ⊕ finAbbrevEq → F} {m : J → eqAddAbbrevEqAdd x → F} {Y : fn298 x → finBool J T x w → F} {f₁ f₂ : Bool × bool2 J x → F}
lemma Struct53.sum_eq_gt_inl (h : Struct53 fn205 c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  have a : ∑ j, fn94 (fun r => m j (.inl r)) ≤ 2 * ∑ b, wt fun j => f₁ (b, j) := by
    simp only [fn94, h.one, eq_gt_elimEq_eq_gt_inl_mul, mul_sum]
    rw [sum_eq_sum_eq_gt fun j b => m j (.inl (.inl b))]
    exact sum_le_sum fun b _ => le_mul_eq_gt (eqAnd c h.one14) (fun j o => congrFun ((h.ok j).1 o) _)
      fun j => congrFun (h.eq j) _
  rw [← sum_eq_sum_eq_gt fun j r => m j (.inl r)]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (by simp) (Nat.mul_le_mul_left _ a)

lemma Struct53.sum_bool_eq_gt (h5 : FinAddBool fn205) (h : Struct53 fn205 c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤ 2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, h₀⟩ := h.tr
  simp only [h.two, eq_gt_elimEq_eq, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun κ _ => le_trans (le_of_eq ?_) (sum_le_sum fun b _ =>
    h5 κ.2 _ (eq_of_one_eq2 (L := Unit) (eqAnd c h.one14) h.ok h.eq κ).1 _ _ (h₀ κ) b)
  simp only [eq_sum_eq_one, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  omega

lemma eq_gt_mapOne_actOn_inl_true_eq (z : boolGridStructBoolFinBool J finAbbrevEq T x w → F) : wt (fun j => mapOneElimDef actOnTheoremStruct em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [eq_gt_inl_add_eq_gt_inr, eq_sum_eq_gt2, eq_sum_eq_gt2, Fintype.sum_option]
  rfl

lemma sum_card_mul_add (h1 : NeZeroImp A) (h5 : FinAddBool fn205) {N : ℕ} (hN : card J ≤ N) {z : boolGridStructBoolFinBool J finAbbrevEq T x w → F}
    (h : eqGtEq4 A fn205 z * eqGt12 (mapOneElimDef actOnTheoremStruct em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, mul2 x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => mapOneElimDef actOnTheoremStruct em e z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
      ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) + wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := struct_eq_gt_inl fn205 actOnTheoremStruct em e h1 h
  have mulPowLe2 := L.sum_eq_gt_inl
  have mulPow2 := L.sum_bool_eq_gt h5
  have cardFinPowLePow := le61 fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have addMulAddFieldAdd : ((x + 2) * (N * w / (2 * (x + 2))) : ℝ) = N * w / 2 := by field_simp
  rw [eq_gt_mapOne_actOn_inl_true_eq, sum_add_distrib, ← Fintype.sum_prod_type' fun h κ =>
    mul2 x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true)))), addMulAddFieldAdd, sum_add_distrib (M := ℕ)]
  simp only [mul2, sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_mul, ← Nat.cast_sum, sum_const, card_univ,
    Fintype.card_bool, nsmul_eq_mul, Prod.mk.eta]
  generalize ∑ b, wt (fun j => z (.inl (.inr (.inr (b, j))))) = n₁ at *
  generalize ∑ b, wt (fun j => z (.inr (.inr (b, j)))) = n₂ at *
  rify at mulPowLe2 mulPow2 cardFinPowLePow hN
  push_cast
  have field7 : (0 : ℝ) ≤ w := w.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_right mulPowLe2 field7, mul_le_mul_of_nonneg_right cardFinPowLePow field7, mul_le_mul_of_nonneg_right hN field7,
    mul_le_mul_of_nonneg_left mulPow2 (show (0 : ℝ) ≤ (x + 2) * w by positivity),
    (by positivity : (0 : ℝ) ≤ x * w * n₁), (by positivity : (0 : ℝ) ≤ w * n₁), (by positivity : (0 : ℝ) ≤ N * w)]

end
end CoreLib.Counting.NSBoolImpGrid
