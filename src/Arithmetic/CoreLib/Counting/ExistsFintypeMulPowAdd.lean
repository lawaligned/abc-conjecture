module

public import Arithmetic.CoreLib.Counting.FinAbbrevEq
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic
import Arithmetic.CoreLib.Counting.ExistsFintypeMulPowMul
import Arithmetic.CoreLib.Counting.ExistsFintypeGoodBoolBoolCube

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

theorem existsFintype_mul_pow_mul_pow_goodBool_boolCube {𝓛 : Struct67} {x c : ℕ} (hψ : 𝓛.FinAddOneAbsEncode) (hn : 𝓛.FintypeExistsBoolCube c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.boolFinAbbrevAbbrev + 1) + (c + 1) * (card 𝓛.finAddOneFinAbbrev + 1)) * 𝓛.T ^ 5 ≤ x)
    (h8 : x ≤ 2 ^ 𝓛.T) : @ExistsFintypeBoolCube Val.fn283 _ _ _ (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : GoodBoolCubeImp 𝓛 x)
      (y : BoolCube 𝓛.T → Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.boolFinAbbrevAbbrev ⊕ 𝓛.finAddOneFinAbbrev × Fin 𝓛.b ⊕ Fin 𝓛.field99 → F) =>
      indic (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.impImp fun g k => y g (.inl k)).eqGt22 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.impImp fun g k => y g (.inl k)).fn68 (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          indic ((P.impImp fun g k => y g (.inl k)).existsSrcOne (g, .inr (.inl (r, false))) ≠ none)) :=
  existsFintype_mul_pow_mul hψ hn hb h5 h6 h7 h8

theorem existsFintype_mul_pow_add [V : Val] {𝓛 : Struct67} {x c s α : ℕ} (hψ : 𝓛.FinAddOneAbsEncode) (hn : 𝓛.FintypeExistsBoolCube c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.boolFinAbbrevAbbrev + 1) + (c + 1) * (card 𝓛.finAddOneFinAbbrev + 1)) * 𝓛.T ^ 5 ≤ x) (h8 : x ≤ 2 ^ 𝓛.T)
    (MonOneAddDiv : Fin (𝓛.H + 1) → (BoolCube 𝓛.T → 𝓛.Pred36 ⊕ Bool × 𝓛.finBoolCubeAbbrev → F) → GroupRing) (hB : ∀ c, ExistsFintypeUnitEq s α (MonOneAddDiv c)) :
    ExistsFintypeBoolCube (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
             10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.finAddOneFinAbbrev + (𝓛.l + 2) * card 𝓛.finAbbrevEqFinBool))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : GoodBoolCubeImp 𝓛 x) (y : BoolCube 𝓛.T → 𝓛.fn3 → F) =>
      P.linForm (fun a => 𝓛.symmOneSymmOneDef y (a.1, .inr a.2)) (fun c z a b => MonOneAddDiv c (fn251 z a b)) (𝓛.fn230 0 y) (𝓛.fn230 1 y) := by
  have eqGt22 : ExistsAtTopDiv.ExistsFintypeGoodBoolBoolCube 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    @ExistsFintypeBoolCube.mono Val.fn283 _ _ _ _ _ _ _ _ _ (existsFintype_mul_pow_mul_pow_goodBool_boolCube hψ hn hb h5 h6 h7 h8) le_rfl le_rfl fun P y =>
      indic_eq_indic (and_congr_right' (ExistsAtTopDiv.eq_iff_inl_eq (y := fun g k => y g (.inr k))).symm)
  exact (ExistsAtTopDiv.existsFintype_card_add_mul eqGt22 hn hb hB).mono (ExistsAtTopDiv.mul_pow_add_pow_add_pow h5 h6 h7) (ExistsAtTopDiv.add_mul_pow_add h5 h7) fun _ _ => rfl

end
end CoreLib.Counting
