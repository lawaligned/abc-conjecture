module

public import Arithmetic.CoreLib.Counting.F670928AddEq
public import Arithmetic.CoreLib.Counting.PermAbsMemNotMem
public import Arithmetic.CoreLib.Counting.IndicTrueEq
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic
import Arithmetic.CoreLib.Counting.ExistsFintypePowMulCardMulPowMul
import Arithmetic.CoreLib.Counting.ExistsFintypeMulCardAdd
import Arithmetic.CoreLib.Counting.Lemmas15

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

theorem of_exists10 (J finAbbrevEq Kg : Type) [Fintype J] [Fintype finAbbrevEq] [Fintype Kg] (σ η : ℕ) (tendstoAtTop : card J ≤ 2 ^ σ) (hη : η ≤ σ) :
    ∃ col : (J × ((Bool ⊕ finAbbrevEq) ⊕ Kg) → F) → J × Fin η → F,
      Struct69 (10 ^ 12 * card J * (card finAbbrevEq + card Kg + σ + 1) ^ 5) col ∧ ∀ c, one8 (fun j k => c (j, .inl k)) →
        (∀ i j, InlTrueEqOneAnd (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η :=
  let ⟨col, eq44, h⟩ := NSLatticeSystem.aux121 (finAbbrevEq := finAbbrevEq) (Kg := Kg) tendstoAtTop η
  ⟨col, NSLatticeSystem.struct67 eq44 (NSLatticeSystem.mul_pow_mul_add_one_pow_le hη), h⟩

theorem existsFintype_pow_mul_card2 (T η : ℕ) (Q J finAbbrevEq Kv : Type) [Fintype Q] [Fintype J] [Fintype finAbbrevEq] [Fintype Kv]
    (tendstoAtTop : card J ≤ 2 ^ (2 * η)) :
    ExistsFintypeBoolCubeImpGroupRing (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card finAbbrevEq + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card finAbbrevEq + η + 1)) (prodEqGtEq (T := T) (Q := Q) (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv))
      (prodEqGtEq (Q := Q × Bool × BoolCube η) (J := Fin 3 × BoolCube η) (finAbbrevEq := Fin η) (Kv := Kv)) :=
  NSEqGtElim3.existsFintype_pow_mul_card_mul_pow_mul of_exists10 T η Q J finAbbrevEq Kv tendstoAtTop

theorem existsFintype_mul_card_add_card_finAbbrev_add (T N : ℕ) (J finAbbrevEq Kv : Type) [Fintype J] [Fintype finAbbrevEq] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (tendstoAtTop : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card finAbbrevEq + T) ^ 8 ≤ 2 ^ T) :
    ExistsFintypeBoolCubeImpGroupRing (100 * N * (card Kv + (card finAbbrevEq + T) ^ 12)) (N * (card finAbbrevEq + T) ^ 10) (100 * N * (card Kv + card finAbbrevEq + T))
      (eqGtEqBoolCube (T := T) (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv))
      (prodEqGtEq (Q := Fin 3) (J := Fin (16 * N)) (finAbbrevEq := Fin T) (Kv := Kv)) :=
  NSEqGtElim3.existsFintype_mul_card_add of_exists10 T N J finAbbrevEq Kv hT tendstoAtTop h1 h2

end
end CoreLib.Counting
