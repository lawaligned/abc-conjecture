module

public import Arithmetic.CoreLib.Counting.FinAbbrevEq
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic
import Arithmetic.CoreLib.Counting.EqOneInvFunEqSymm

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

theorem existsAbs_mul_div_pow {𝓛 : Struct67} {P : FrameDefFintype} {k nR n2 G q₀ u x : ℕ} {fn276 : Bool → ℕ} {E : (𝓛.boolCubeAddOneDefEqGt → F) → GroupRing}
    {f : (BoolCube 𝓛.T → 𝓛.fn3 → F) → GroupRing} (h : Pred54 P k P.σ nR n2 G q₀ u fn276 E
      fun w : 𝓛.fn3 × BoolCube 𝓛.T' → Term (𝓛.l + 1) => f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : fn276 false ≤ card 𝓛.boolCubeFinAdd) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T) (h3 : n2 ≤ G * (𝓛.field99 * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.fn290 ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.field99 + 𝓛.field65 + (𝓛.H + 1) * (𝓛.π + card 𝓛.fn293 * (u + card 𝓛.field48 + card 𝓛.fn290) + 1)) *
      (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (h8 : x ≤ 2 ^ 𝓛.T) :
    ∃ eqGt12 : GoodBoolCubeImp 𝓛 x, ∀ L : (BoolCube 𝓛.T → 𝓛.fn3 → F) → GroupRing, (∀ y, SupportedBetween 0 P.i₀ (L y)) → ∑ y, nrm P.Struct60.D (L y) ≤ 2 ^ P.c →
      ExistsAbsSub (2 * k / 2 ^ P.Struct60.s) (aux25 P.Struct60.H P.i₀ (∑ y, L y * f y))
        (aux25 P.Struct60.H (P.i₀ + k) (∑ y, L y * ∑ κ, indic (eqGt12.good κ) * (eqGt12.impImp κ).val E (𝓛.symmOneSymmOneDef y))) := by
  obtain ⟨R, optionBoolOption, _, _, fn225, V, h9, hR, x2, hS⟩ := h
  generalize hA : 𝓛.k₀ + k + 𝓛.field99 + 𝓛.field65 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.fn293 * (u + card 𝓛.field48 + card 𝓛.fn290) + 1) = A at h7
  generalize hq : q₀ + 10 * 𝓛.T = q at h7
  obtain ⟨hA1, hV, hu⟩ := LeMulImp.fn23 hA
  obtain ⟨x3, hN, x4, hk⟩ := LeMulImp.mul_pow_mul_le_pow_mul_add hA1 (by omega) (h7.trans h8)
  have hx : A * 2 ^ 𝓛.T * q ^ 1030 ≤ x * 2 ^ 𝓛.T := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ h7
  clear h7 hA
  obtain ⟨x5, c0, c1⟩ := LeMulImp.none_eq_zero_and (optionBoolOption := optionBoolOption) (arg46 := Fin (2 * 𝓛.T)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨boolCubeImpField, tg, hF, hc, hw⟩ := hS false 𝓛.boolCubeFinAdd _ _ (LeMulImp.eqElimEqGtCond (LeMulImp.eqOneInvFunEqSymm 𝓛)) x5 (A * 2 ^ 𝓛.T) q (2 * 𝓛.T + 1)
    (LeMulImp.eqElim_none_eq_zero _) c0 h1 hu (by simp; omega) (by rw [pow_succ]; omega) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ BoolCube 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hR.trans h2)
  let abbrevDivNotEq := fun κ : BoolCube 𝓛.T × Fin 𝓛.k₀ → F =>
    (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ NSAux.And3 P.σ fn225 fun r => κ (e r)
  obtain ⟨impImp, p1, p2⟩ := LeMulImp.impSrc_abbrevDiv_imp_impImp (abbrevDivNotEq := abbrevDivNotEq) (v := fun κ => V fun r => κ (e r)) (q := q) c0 c1 (hF.eq_gt_eq_gt2 e)
    (fun κ g => hw _ (.inr g.2)) (fun κ g => Nat.le_of_mul_le_mul_left ((hc _ g.2).trans h3) hG) hV x3
    (by rw [Fintype.card_fin]; omega) h4
  have mulAddOneAddMul : card (BoolCube 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  have h10 := p2.sub_sumLog (Struct69.add_one e (w := 2 * 𝓛.T + 1) P.σ h9.1 (by rw [mulAddOneAddMul, pow_succ]; omega))
  refine ⟨⟨fun κ => abbrevDivNotEq fun p => κ p.1 p.2, fun κ => impImp fun p => κ p.1 p.2, fun κ g => (p1 _ g).1,
    h10.le ?_ fun _ => rfl⟩, fun L l1 field51 => ?_⟩
  · refine (LeMulImp.one_add_mul_pow (by omega) (by omega) ?_ (hV.card_boolCube_option_fin (by omega))).trans hx
    rw [mulAddOneAddMul, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show _ ≤ 3 * (A * 2 ^ 𝓛.T) by omega)
      (show _ ≤ q by omega))).trans_eq (by ring)
  · convert LeMulImp.existsAbs_mul_div_pow_aux_sum_mul h9 hQ e L l1 field51 using 4 with y
    refine (Fintype.sum_equiv (Equiv.curry _ _ F) _ _ fun κ => ?_).symm
    change _ = indic (abbrevDivNotEq κ) * (impImp κ).val E _
    by_cases g : abbrevDivNotEq κ
    · rw [(p1 κ g).2]
    · rw [indic_eq_zero g, zero_mul, zero_mul]

end
end CoreLib.Counting
