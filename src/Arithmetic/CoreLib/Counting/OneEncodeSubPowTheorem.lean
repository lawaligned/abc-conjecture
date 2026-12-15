module

public import Arithmetic.CoreLib.Counting.ExistsMidBoolCube
import Arithmetic.CoreLib.Counting.CardBoolBoolBoolCubeLe
import Arithmetic.CoreLib.Counting.OneVarsVariable
import Arithmetic.CoreLib.Counting.ElimEqEqGtEq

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

open NSAux

def ExistsFintypeImp5 (P : FrameDefFintype) (k σ₁ nR : ℕ) (f3 sz : Bool → ℕ) {X boolCubeAddOneDefEqGt : Type} [Fintype X] [Fintype boolCubeAddOneDefEqGt] (E : (boolCubeAddOneDefEqGt → F) → GroupRing)
    (f : (X → F) → GroupRing) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (fn225 : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → GroupRing), EqSomeImpLeOne P k f fn225 V ∧
    card R ≤ nR ∧ ∀ le24, ∃ f4 : ((R ⊕ X) ⊕ Fin (f3 le24) × boolCubeAddOneDefEqGt → F) → GroupRing, DefStructImp (sz le24) f4 ∧ (∀ x, ExistsSignTypeEq (f4 x)) ∧
      ∀ κ, le24 = true ∨ And3 σ₁ fn225 κ → ∀ x,
        V κ x = ∑ w, f4 (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem existsFintype_eq_gt_mul {P : FrameDefFintype} {k σ₁ nR n2 G q₀ u l Λ : ℕ} {fn276 : Bool → ℕ} {X fn286 field48 fn290 : Type} [Fintype X] [Fintype fn286]
    [Fintype field48] [Fintype fn290] (e : X ≃ fn286 × BoolCube l) {E : (field48 ⊕ fn290 × BoolCube l → F) → GroupRing} {f : (X → F) → GroupRing}
    (h : Pred54 P k σ₁ nR n2 G q₀ u fn276 E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (fn276 b * (u + card (field48 ⊕ fn290 × BoolCube l)) + card X + 1) ≤ 2 ^ Λ) (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    ExistsFintypeImp5 P k σ₁ nR fn276 (fun b => 2 * fn276 b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (fn276 b * card (field48 ⊕ fn290 × BoolCube l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, optionBoolOption, _, _, fn225, V, x2, hR, x3, H⟩ := h
  have hX : card X = card (fn286 × BoolCube l) := Fintype.card_congr e
  let ε : (X → F) ≃ (fn286 → Term l) := (e.arrowCongr (.refl F)).trans (Equiv.curry ..)
  refine ⟨R, ‹_›, fn225, fun κ x => V κ (ε x), ?_, hR, fun le24 => ?_⟩
  · simpa [ε] using x2.eq_gt_eq_gt ε
  have h1 := h1 le24
  rw [mul_add (fn276 le24)] at h1
  have h6 : card fn286 ≤ card X := by
    rw [hX, Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  obtain ⟨x4, h0⟩ := none_eq_zero (A := fn286) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨x5, x6⟩ := none_eq_zero (A := optionBoolOption) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨boolCubeImpField, tg, hF, -, x7⟩ := H le24 (Fin (fn276 le24)) (Fin Λ) (Fin Λ) x4 x5 (fn276 le24 * u) (q₀ + 3 * Λ) Λ h0 x6
    (by simp) (by simp) (by simp only [Fintype.card_fin]; omega) (by omega) h3
  have hΛ := NSDeduction.card_boolBool_boolCube_le (fn286 := fn286) (boolCubeFinAdd := Fin (fn276 le24)) (field48 := field48) (fn290 := fn290) (l := l)
  have h8 := NSDeduction.eq44 e h0 x6 hF (hΛ.trans (by rw [Fintype.card_fin]; omega))
  rw [Fintype.card_fin, ← hX] at h8
  refine ⟨_, @aux523 .fn283 _ _ _ _ h8 ?_, fun _ => ExistsSignTypeEq.indic _, fun κ hκ x => NSDeduction.eq_sum_indic_boolCube (x7 κ hκ) (ε x)⟩
  simp only [mul_assoc]
  omega

theorem struct_zero_pow_mul_card_mul_false [Val] {P : FrameDefFintype} {k σ₁ nR T field54 x : ℕ} {f3 sz : Bool → ℕ} {X boolCubeAddOneDefEqGt Q : Type} [Fintype X] [Fintype boolCubeAddOneDefEqGt]
    [Fintype Q] {E : (boolCubeAddOneDefEqGt → F) → GroupRing} {f : (X → F) → GroupRing} (h : ExistsFintypeImp5 P k σ₁ nR f3 sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (field54 * 2 ^ T))
    (h3 : (card Q + field54 + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    fn153 P.Struct60 P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + f3 false * card boolCubeAddOneDefEqGt + nR + (k + 1) * T) +
            field54 * (sz true + f3 true * card boolCubeAddOneDefEqGt + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + f3 false * card boolCubeAddOneDefEqGt + 3 * T) + field54 * (nR + card X + f3 true * card boolCubeAddOneDefEqGt + 3 * T)⟩
      (prodEqGtStructureImpSrc (T := T) (J := Q) f) (both (eqGtEqBoolCube (J := Q ⊕ Fin field54) (finAbbrevEq := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (prodEqGtStructureImpSrc (J := Q × Fin (f3 false) ⊕ Fin field54 × Fin (f3 true)) E)) :=
  let ⟨_, _, _, _, hV, hR, H⟩ := h
  struct_zero_pow_mul hV hR H h0 hT h1 h2 h3 h4 h5

def oneEncodeSubPowTheorem (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (encode v : ℤ) - 2 ^ d)

theorem mul_mul_add2 [V : Val] {Struct60 : Frame} {T i c h D₁ m d k W : ℕ} {J boolCubeAddOneDefEqGt : Type} [Fintype J] [Fintype boolCubeAddOneDefEqGt] {E : (boolCubeAddOneDefEqGt → F) → GroupRing}
    (hE : ∀ x, nrm D₁ (E x) ≤ 2 ^ m ∧ SupportedBetween 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d) (h2 : 2 ^ d ≤ Struct60.D)
    (hV : ∀ j ≤ i, V.Struct57 j (oneEncodeSubPowTheorem d)) (h3 : card boolCubeAddOneDefEqGt + (i + 1) * (d + 1) + 3 ≤ k) (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : Struct60.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + Struct60.s ≤ h) :
    fn153 Struct60 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodEqGtStructureImpSrc (T := T) (J := J) E)
      (prodDeductionEq (Q := Fin W) (J := Fin (2 ^ (2 * k))) (finAbbrevEq := Fin (k - 2)) (Kv := Fin 2)) :=
  NSWindowExistsRole.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end CoreLib.Counting
