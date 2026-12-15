module

public import Arithmetic.CoreLib.Counting.ExistsElimEqExistsAnd

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace LeMulImp
variable {𝓛 : Struct67} {N q s : ℕ}

def CardMulCard (𝓛 : Struct67) (N : ℕ) : Prop :=
  card 𝓛.boolCubeFinAdd * (card 𝓛.field48 + card 𝓛.fn290) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.field99 + 𝓛.field65 + 1) ≤ N

namespace CardMulCard
variable (h : CardMulCard 𝓛 N)
include h
lemma fn142 : card (𝓛.boolCubeFinAdd × 𝓛.fn290) + card (Pred63 𝓛) ≤ N := by
  have e : card (Pred63 𝓛) = 2 ^ 𝓛.T * 𝓛.field99 := by simp
  rw [Fintype.card_prod, e]
  simp only [CardMulCard, mul_add] at h
  omega
lemma oneEq : card 𝓛.bool + 1 ≤ 2 * N := by
  have e : card 𝓛.bool = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + 2 * (2 ^ 𝓛.T * 𝓛.field99) + 2 ^ 𝓛.T * 𝓛.field65 := by simp; ring
  have := Nat.two_pow_pos 𝓛.T
  simp only [CardMulCard, mul_add, mul_one] at h
  omega
lemma card_boolCube_mul_card : card 𝓛.boolCubeFinAdd * card 𝓛.field48 ≤ N := by simp only [CardMulCard, mul_add] at h; omega
lemma aux10 : 2 ^ 𝓛.T ≤ N := by simp only [CardMulCard, mul_add] at h; omega

variable {arg46 : Type} [Fintype arg46]
lemma fn38 (h3 : card arg46 + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.boolCubeFinAdd * card (𝓛.field48 ⊕ 𝓛.fn290 × ((Bool ⊕ 𝓛.finAbbrevEq) ⊕ Option arg46 ⊕ Unit)) ≤ N * q := by
  have a : card ((Bool ⊕ 𝓛.finAbbrevEq) ⊕ Option arg46 ⊕ Unit) ≤ q := by simp; omega
  have b : card 𝓛.boolCubeFinAdd * (card 𝓛.field48 + card 𝓛.fn290) ≤ N := le_of_add_le_left h
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.fn290]
  calc _ ≤ card 𝓛.boolCubeFinAdd * (card 𝓛.field48 * q + card 𝓛.fn290 * q) := by
        gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
    _ = card 𝓛.boolCubeFinAdd * (card 𝓛.field48 + card 𝓛.fn290) * q := by ring
    _ ≤ _ := by gcongr
lemma card_boolCube_option_finAbbrev (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.boolCubeFinAdd × 𝓛.fn290) × Option 𝓛.finAbbrevEq) ≤ N * q := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (le_of_add_le_left h.fn142) (by simp; omega)
lemma eq5 (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.bool × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul (le_of_add_le_left h.oneEq) (by simpa)
lemma field161 (h3 : card arg46 + 1 ≤ q) : card (Fin (card (Pred63 𝓛)) × Option arg46) ≤ N * q := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (le_of_add_le_right h.fn142) (by simpa)
lemma card_boolCube_option_fin (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (BoolCube 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.fn293) × (𝓛.field48 ⊕ 𝓛.fn290 × Option 𝓛.finAbbrevEq) ⊕
      (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field99 × Bool ⊕ Fin 𝓛.field65) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (BoolCube 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.fn293) × (𝓛.field48 ⊕ 𝓛.fn290 × Option 𝓛.finAbbrevEq) ⊕
      (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field99 × Bool ⊕ Fin 𝓛.field65) × Option (Fin 𝓛.b))) = card 𝓛.boolCubeFinAdd * card 𝓛.field48 +
      card ((𝓛.boolCubeFinAdd × 𝓛.fn290) × Option 𝓛.finAbbrevEq) + card (𝓛.bool × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by simp; ring
  have := h.card_boolCube_mul_card
  have := h.aux10
  have := h.card_boolCube_option_finAbbrev (q := q) (by omega)
  have := h.eq5 (q := q) (by omega)
  have := Nat.le_mul_of_pos_right N (show 0 < q by omega)
  omega
lemma fn20 (h3 : card arg46 + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.boolCubeFinAdd × (𝓛.field48 ⊕ 𝓛.fn290 × ((Bool ⊕ 𝓛.finAbbrevEq) ⊕ Option arg46 ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (Pred63 𝓛)) × Option arg46) ⊕
      (𝓛.boolCubeFinAdd × 𝓛.fn290) × Option 𝓛.finAbbrevEq) ⊕ 𝓛.bool × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (BoolCube 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.fn293) × (𝓛.field48 ⊕ 𝓛.fn290 × Option 𝓛.finAbbrevEq) ⊕
        (𝓛.finAddOneFinAbbrev ⊕ Fin 𝓛.field99 × Bool ⊕ Fin 𝓛.field65) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have := h.fn38 (arg46 := arg46) (q := q) (by omega)
  have := h.card_boolCube_option_finAbbrev (q := q) (by omega)
  have := h.eq5 (q := q) (by omega)
  have := h.field161 (arg46 := arg46) (q := q) (by omega)
  have := h.card_boolCube_option_fin (q := q) (by omega)
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h.aux10
  have : 17 ≤ N * q := by nlinarith
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have : 11 * (N * q) + 9 * (N * q ^ 4) ≤ N * q ^ 100 := by
    have : N * q ≤ N * q ^ 1 := by simp
    nb
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_empty,
    Fintype.card_prod 𝓛.boolCubeFinAdd, mul_assoc 3]
  omega
end CardMulCard

end LeMulImp
end
end CoreLib.Counting
