module

public import Arithmetic.CoreLib.Counting.MapOneElimDef

@[expose] public section

namespace CoreLib.Counting.NSBoolImpGrid
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J finAbbrevEq : Type} [Fintype J] [Fintype finAbbrevEq]

lemma card_eq_mul_add : card (fn298 x) = 2 * (x + 2) := by simp
lemma card_eqAdd_eq_mul : card (eqAddAbbrevEqAdd x) = 3 * x + 7 := by simp; omega
lemma card_eqAdd_le_mul (h : 3 * x + 7 ≤ w) : card (eqAddFinAbbrev x w) ≤ 2 * (x + 2) * w := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (x * w)]
lemma card_struct_le_mul_add_pow_mul : card (Struct49 x w) ≤ 2 * (x + 2) ^ 2 * w := by
  have := sum_le_card_nsmul (univ : Finset (Fin (x + 2))) (fun c => c.1 * w) ((x + 2) * w) fun c _ =>
    Nat.mul_le_mul_right _ c.2.le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin, card_univ, smul_eq_mul] at *
  linarith
lemma card_bool_le_mul (hN : card J ≤ N) : card (bool2 J x) ≤ 5 * (x + 2) * N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left x hN, Nat.zero_le (x * N)]
lemma card_boolFin_add_one (hN : card J ≤ N) : card (fn298 x × J × boolFinMul (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  have : card (boolFinMul (x + 1)) ≤ 10 * (x + 2) := by simp; omega
  rw [Fintype.card_prod, Fintype.card_prod J, card_eq_mul_add]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN this)).trans_eq (by ring)
lemma card_optionEq_le_mul (hN : card J ≤ N) : card (optionEqAddBoolFin J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have := card_boolFin_add_one (x := x) hN
  have : card (Option (eq_add x) × J) ≤ 2 * (x + 2) ^ 2 * N := by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (by simp; nlinarith) hN
  rw [Fintype.card_sum]; linarith [Nat.zero_le ((x + 2) ^ 2 * N)]
lemma add_le_add_pow : x + 2 ≤ (x + 2) ^ 2 := Nat.le_self_pow two_ne_zero _

lemma card_structBool_add_card (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (structBoolAbbrev J x w) + card (finBoolBoolAbbrev J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have a1 := Nat.mul_le_mul hN (add_le_add ((card_eqAdd_le_mul h).trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 add_le_add_pow)))
    (card_struct_le_mul_add_pow_mul (x := x) (w := w)))
  have a2 := Nat.mul_le_mul ((card_bool_le_mul (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 add_le_add_pow)))
    (show 1 ≤ w by omega)
  have a3 := Nat.mul_le_mul (card_boolFin_add_one (x := x) hN)
    (show card ((Bool ⊕ Fin (τ + C₁)) ⊕ Fin w) ≤ 2 * w by simp; omega)
  rw [Fintype.card_prod, mul_assoc, ← Fintype.card_prod (J × _)] at a3
  rw [Fintype.card_sum, Fintype.card_sum (α := fn298 x × _), Fintype.card_prod J, Fintype.card_sum (α := eqAddFinAbbrev x w),
    Fintype.card_prod Bool (bool2 J x), Fintype.card_prod (fn298 x), Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * w)]

lemma card_bool_finAbbrev_le (hN : card J ≤ N) (hT : card finAbbrevEq ≤ τ) : card (bool J finAbbrevEq x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have t : 1 ≤ τ + 1 := by omega
  have a1 := Nat.mul_le_mul hN (show card (Bool ⊕ finAbbrevEq) ≤ (x + 2) ^ 2 * (τ + 1) by
    have := Nat.mul_le_mul_right (τ + 1) (add_le_add_pow (x := x)); simp; nlinarith [Nat.zero_le (x * τ)])
  have a2 := Nat.mul_le_mul (Nat.mul_le_mul hN (show card (eqAddAbbrevEqAdd x) ≤ 4 * (x + 2) ^ 2 by
    have := add_le_add_pow (x := x); rw [card_eqAdd_eq_mul]; omega)) t
  have a3 := Nat.mul_le_mul (card_boolFin_add_one (x := x) hN) t
  have x2 := Nat.mul_le_mul ((card_bool_le_mul (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 add_le_add_pow))) t
  rw [Fintype.card_sum, Fintype.card_sum (α := J × _), Fintype.card_sum (α := fn298 x × _),
    Fintype.card_sum (α := Bool × _), Fintype.card_prod J, Fintype.card_prod J (eqAddAbbrevEqAdd x), Fintype.card_prod Bool,
    Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * (τ + 1))]

lemma mul_pow_add_pow_add_pow (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × bool2 J x) + (card (Bool × bool2 J x) +
    (card J * (200 * (s + x * w + card (eqAddFinAbbrev x w) + card (Struct49 x w))) + card (fn298 x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := add_le_add_pow (x := x)
  have a1 : s + x * w + card (eqAddFinAbbrev x w) + card (Struct49 x w) ≤ 5 * (x + 2) ^ 2 * (s + w) := by
    have := card_eqAdd_le_mul h; have := card_struct_le_mul_add_pow_mul (x := x) (w := w)
    nlinarith [Nat.mul_le_mul_right w q, Nat.mul_le_mul_right s q, Nat.zero_le (x * s)]
  have a2 := Nat.mul_le_mul ((card_bool_le_mul (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 q)))
    (show 1 ≤ s + w by omega)
  rw [Fintype.card_prod Bool, Fintype.card_bool, card_eq_mul_add]
  linarith [Nat.mul_le_mul hN a1, Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w)))]

lemma card_mul_add_card (hN : card J ≤ N) : card J * (2 * s) + card (fn298 x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (fn298 x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := add_le_add_pow (x := x)
  have a1 := Nat.mul_le_mul hN (show 2 * s ≤ (x + 2) ^ 2 * (s + w) from Nat.mul_le_mul (by omega) (by omega))
  have a2 := Nat.mul_le_mul_left (2 * (x + 2) * N) (show (x + 1) * w ≤ (x + 2) * (s + w) from
    Nat.mul_le_mul (by omega) (by omega))
  rw [card_eq_mul_add]
  constructor <;> linarith [Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w))), Nat.zero_le ((x + 2) * (C₁ * N * (s + w)))]

end
end CoreLib.Counting.NSBoolImpGrid
