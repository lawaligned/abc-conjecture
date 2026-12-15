module

public import Arithmetic.CoreLib.Counting.BoolFinMul
import Arithmetic.CoreLib.Counting.EqGtMapOneActOn
import Arithmetic.CoreLib.Counting.SumCardMulAdd
import Arithmetic.CoreLib.Counting.CardMulAddCard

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
variable [Val]

abbrev boolGridBool (J finAbbrevEq : Type) (x w : ℕ) := J × ((Bool ⊕ finAbbrevEq) ⊕ Grid x w) ⊕ Bool × J × Grid x w

def FintypeCardLeImpLe (D i : ℕ) (p : AbbrevTriEq) (x w s C : ℕ) : Prop := ∀ (J finAbbrevEq : Type) [Fintype J] [Fintype finAbbrevEq] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card finAbbrevEq ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' bool2 bool : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype bool2) (_ : Fintype bool)
    (F₁ : (boolGridBool J finAbbrevEq x w → F) → (A₁ → F) → GroupRing) (fn205 : ((boolGridBool J finAbbrevEq x w ⊕ A₁) ⊕ A₂ → F) → GroupRing)
    (r : ((boolGridBool J finAbbrevEq x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → bool2 → A₁) (f₂ : Bool → bool2 → A₂) (nm : ((boolGridBool J finAbbrevEq x w ⊕ A₁) ⊕ A₂ → F) → bool → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧ card bool2 ≤ C * N ∧ card bool ≤ C * N * (τ + 1) ∧
    fn163 (C * N * (s + w)) fn205 ∧ (∀ z, SupportedBetween i (i + 2) (fn205 z) ∧ nrm D (fn205 z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, Unary (r · j)) ∧
    Exists2 D i p N (C * N * w) (fun z : boolGridBool J finAbbrevEq x w → F => eqGt12 (fun j => z (.inl j)) *
      indic (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁ (fun _ a c => wt fun j => a (f₁ c j)) ∧
    Exists2 D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (boolGridBool J finAbbrevEq x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => fn205 (Sum.elim (Sum.elim z.1 z.2) a) * eqGt12 (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧ z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, CutOutInWeight (Sum.elim (fun _ => false) fun q : Bool × J × Grid x w => q.1 == h) (b h)
        fun z : boolGridBool J finAbbrevEq x w → F => ∑ a₁, ∑ a₂, indic (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (fn205 (Sum.elim (Sum.elim z a₁) a₂) * eqGt12 (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → fn205 z * eqGt12 (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open NSBoolImpGrid in
theorem fintypeCard_of_exists_val (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : AbbrevTriEq) (w s : ℕ), ExistsBoolImp2 D i p x w s →
    (∀ x' ≤ x + 1, FintypeCardLe10 D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → FintypeCardLeImpLe D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s ⟨A, r1, r2, x2, x3, x4, x5⟩ tr J finAbbrevEq _ _ N k τ tendstoAtTop hN hT hk hw => ?_⟩
  have q := add_le_add_pow (x := x)
  have c1 : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.mul_le_mul_right C₁ q]
  have c2 : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  have n1 := mul_pow_add_pow_add_pow (C₁ := C₁) (s := s) (x := x) (w := w) tendstoAtTop
  have h6 := card_mul_add_card (C₁ := C₁) (s := s) (x := x) (w := w) tendstoAtTop
  generalize 2000 * (x + 2) ^ 2 * (C₁ + 1) = C at *
  have powMulField : C + τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 1 ≤ C by omega)]
  choose fn205 t1 t2 x6 using fun c : Fin (x + 2) => tr c (Nat.le_of_lt_succ c.2) J finAbbrevEq N k τ tendstoAtTop hN hT hk
    ((Nat.mul_le_mul_right _ (by omega)).trans hw)
  obtain ⟨actOnTheoremStruct⟩ := Function.Embedding.nonempty_of_card_le (α := finAbbrevEq) (β := Fin (τ + C₁)) (by simp; omega)
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := eqAddAbbrevEqAdd x) (β := Fin w) (by simp; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (Option (eq_add x) ⊕ fn298 x) ⊕ Fin (τ + C₁))
    (β := Fin (τ + C)) (by simp; omega)
  have f3 : FinAddBool2 fn205 (N * w / (2 * (x + 2))) := fun κ c v α => ((x6 κ c v).2.2.2 α).mono (le_of_eq (by
    simp only [mul2]; push_cast; ring))
  refine ⟨structBoolAbbrev J x w, finBoolBoolAbbrev J (Fin (τ + C₁)) x w, optionEqAddBoolFin J x, bool2 J x, bool J finAbbrevEq x, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, eqEq11 A, eqGtEq4 A fn205, mapOneElimDef actOnTheoremStruct em e, fun c j => .inr (c, j), fun c j => .inr (c, j),
    fun z q => z (elimEqGt9 q), (card_structBool_add_card tendstoAtTop (by omega) (by omega)).trans (by gcongr), card_optionEq_le_mul tendstoAtTop,
    (card_bool_le_mul tendstoAtTop).trans (Nat.mul_le_mul_right _ (by omega)), (card_bool_finAbbrev_le tendstoAtTop hT).trans (by gcongr),
    aux523 (card_bool_add_card r1 t1) (n1 (by omega)), fun z => (supportedBetween_add_eqGt_and r2 t2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two h6.1), eq_gt_mapOne_actOn actOnTheoremStruct em e, (exists_card_zero_boolGrid x2 x3 x4).mono tendstoAtTop (Nat.zero_le _),
    (exists_add_one_card_mul_card_mul fn205 actOnTheoremStruct em e x3 r2 fun κ c v => (x6 κ c v).1).mono ?_ h6.2, mapOne_actOn_inl_true actOnTheoremStruct em e, fun ν =>
    ⟨_, eq_gt_sum_indic fn205 actOnTheoremStruct em e x2 x3 x5 f3 (fun κ c v => (x6 κ c v).2.2.1) ν, fun z hz h => ?_⟩⟩
  · rw [card_eq_mul_add, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · subst hz
    have := sum_card_mul_add actOnTheoremStruct em e x3 (fun κ c v => (x6 κ c v).2.1) tendstoAtTop h
    rw [Fintype.sum_bool, add_comm] at this
    exact this

end
end CoreLib.Counting
