module

public import Arithmetic.CoreLib.Counting.Lemmas13

@[expose] public section

namespace CoreLib.Counting.Choice
open Log2 NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)

variable {k : Zero5} {field103 : StructureLamC₀'} {P : Lam} {g : StructureMulEqZero} (h : Choice k field103 P g)
include h

section
variable (ε ψ cn)

theorem lePow_card_finPow_finAdd : LePowDef (card (P.finPowDefEq k ε ψ cn).finAddOneFinAbbrev) (P.b + g.p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact h.powerOf.H.up.mul h.powerOf.π.up
theorem lePow_card_finPow_finAbbrev : LePowDef (card (P.finPowDefEq k ε ψ cn).finAbbrevEqFinBool) (g.R + 2) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  change LePowDef (P.field70 + (P.field99 + P.field65)) _
  tac_cases_hoice h
  tac_apply_w h
omit h in
theorem card_finPow_finBool_eq : card (P.finPowDefEq k ε ψ cn).finBoolCubeAbbrev = P.H * (P.π * 2 ^ P.l) := by simp
theorem lePow_card_finPow_finBool : LePowDef (card (P.finPowDefEq k ε ψ cn).finBoolCubeAbbrev) (g.Ω + 10 * g.ζ) := by
  rw [card_finPow_finBool_eq]
  tac5 h
  tac_apply_w h
theorem pred_card_finPow_finBool : Pred53 (card (P.finPowDefEq k ε ψ cn).finBoolCubeAbbrev) (g.Ω + 9 * g.ζ + g.ν) := by
  have : Pred53 P.H (P.b - 1) := by
    have e : P.H + 1 = 2 ^ (P.b - 1) * 2 := by rw [h.powerOf.H, ← pow_succ, Nat.sub_add_cancel (by aux476 h)]
    have := Nat.two_pow_pos (P.b - 1)
    unfold Pred53
    omega
  rw [card_finPow_finBool_eq]
  tac_cases_hoice h
  tac_apply_w2 h
theorem lePow_card_finPow_add : LePowDef (card (P.finPowDefEq k ε ψ cn).fn3) (g.Ω + 11 * g.ζ) := by
  have e : card (P.finPowDefEq k ε ψ cn).fn3 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.field65) := by simp
  rw [e]
  tac_cases_hoice h
  tac_apply_w h
theorem lePow_card_finPow_boolFin : LePowDef (card (P.finPowDefEq k ε ψ cn).boolFinAbbrevAbbrev) (g.p + 2 * g.τ) := by
  have e : card (P.finPowDefEq k ε ψ cn).boolFinAbbrevAbbrev = card P.fn293 * card (P.predMulAddOneMul k) +
      (card P.fn293 * card (P.finPowMulAdd k) + (P.π + (P.field70 + (P.field99 * 2 + P.field65)))) * (2 + (P.T + P.T)) := by
    simp only [Fintype.card_sum, Fintype.card_prod P.fn293, Fintype.card_prod (P.finPowDefEq k ε ψ cn).abbrev2,
      Fintype.card_prod (Fin P.field99), Fintype.card_fin, Fintype.card_bool]
  rw [e]
  tac2 h
  tac_apply_w h
end

omit h in
theorem addOne_lt_field : P.addOneMulDefStruct k < P.r k field103 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)

omit h in
theorem struct_eq {j : ℕ} (hj : P.addOneMulDefStruct k ≤ j) : (P.Struct60 k).H j = P.h := by
  have : P.i₁ k ≤ P.addOneMulDefStruct k := Nat.le_add_right ..
  simp only [Lam.Struct60]
  split_ifs <;> omega

theorem struct_lt_pow (j : ℕ) : (P.Struct60 k).H j < 2 ^ P.w := by
  simp only [Lam.Struct60]
  tac5 h
  split_ifs <;> tac3 h

omit h in
theorem abs_oneEncode_abs_le (d : ℕ) (v : Fin (d + 1) → F) : |(oneEncodeSubPowTheorem d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  have : (Comp.encode v : ℤ) < 2 ^ (d + 1) := by exact_mod_cast Comp.encode_lt_pow_prj v
  rw [oneEncodeSubPowTheorem, abs_le]
  push_cast
  omega

theorem eqEq_field_isValid_zero {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.eqEqAddOneAdd k field103 φ).IsValid P.D 0 (P.r k field103) :=
  (Val.eqEq_isValid_lo' hφ (Nat.zero_le _) le_rfl).aux16
    (Val.eqEq_isValid_lo' (fun v => h.powerOf.D ▸ abs_oneEncode_abs_le P.d v) le_rfl ((Nat.zero_add _).trans_le addOne_lt_field))

theorem card_eqEq_field_mul (φ) : card (P.eqEqAddOneAdd k field103 φ).field61 * 2 ^ (P.eqEqAddOneAdd k field103 φ).a ≤ 2 ^ P.field171 := by
  have aux230 : card (P.eqEqAddOneAdd k field103 φ).field61 = P.r k field103 := by
    change card (Fin ((P.H + 1) * (P.p k field103).f670928) ⊕ Fin (P.addOneMulDefStruct k + 1)) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm, Lam.r]
  refine le110 ((aux230 ▸ h.lePow_field_mul).mul (.pow7 _)) (.pow7 _) ?_
  change 12 * g.ζ + (8 * P.n + 8 + (P.d + 1)) ≤ _
  rw [h.lin.field171]
  tac_cases_hoice h
  tac3 h

theorem lePow_div_add : LePowDef (P.h / P.D) (g.Ω + P.T) := (h.lePow_add_mul_add.aux104 h.powerOf.D.lo).mono (by aux476 h)
theorem lePow_field_mul2 : LePowDef P.field171 (74 * g.ζ) := h.lin.field171 ▸ h.powerOf.kt.up
theorem lePow_pow_field : LePowDef (2 ^ P.field171) g.Ω := (LePowDef.pow7 _).mono (by have := h.sc.kt; aux476 h)
theorem lePow_add : LePowDef P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  tac5 h
  tac_apply_w h

section
variable (ε ψ cn)

local macro "tac" : tactic => `(tactic|
  (tac2 h
   have := h.lePow_card_finPow_finAdd ε ψ cn; have := h.lePow_card_finPow_finAbbrev ε ψ cn; have := h.lePow_card_finPow_finBool ε ψ cn; have := h.lePow_card_finPow_add ε ψ cn
   have := h.lePow_card_finPow_boolFin ε ψ cn; have := h.lePow_div_add; have := h.lePow_field_mul2; have := h.lePow_pow_field; have := h.lePow_add
   have := h.lePow_pre_add_mul4; have := h.lePow_pre_add_mul3; have := h.lePow_field_add_mul_add_mul; have := h.lePow_field_add_mul3; have := h.lePow_field_add_mul; have := h.lePow_field_mul))

theorem add_one_mul_card : (P.k₀ + (P.H + 1) * (card (P.finPowDefEq k ε ψ cn).boolFinAbbrevAbbrev + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.finPowDefEq k ε ψ cn).finAddOneFinAbbrev + 1)) * P.T ^ 5 ≤ P.field112 := by
  tac
  tac3 h
theorem field_le_card_finPow : (P.p k field103).S ≤ card (P.finPowDefEq k ε ψ cn).finBoolCubeAbbrev := le110 h.lePow_field_add_mul2 (h.pred_card_finPow_finBool ε ψ cn) (by omega)
theorem mul_field_mul_pow2 : 20 * P.field112 * P.T ^ 4 + (P.H + 1) * ((P.p k field103).s + card (P.finPowDefEq k ε ψ cn).finBoolCubeAbbrev) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.finPowDefEq k ε ψ cn).finAddOneFinAbbrev +
      (P.l + 2) * card (P.finPowDefEq k ε ψ cn).finAbbrevEqFinBool) ≤ P.field90 := by
  tac
  tac3 h
theorem pow_mul_field_add : (10 ^ 5 * (P.field90 + 2 ^ P.field171) * (P.field171 + 1) ^ 3 + 1) * 2 ^ (P.field171 + P.T) + P.D < 2 ^ P.w := by
  have kt := h.sc.kt
  have := h.lePow_field_mul2; have := h.lePow_pow_field
  tac_cases_hoice h
  apply lt7
  · tac_with_reducible
  · tac_with_reducible2
  · clear * - h kt
    aux476 h
theorem aux499 : 10 ^ 7 * (10 ^ 5 * (P.field90 + 2 ^ P.field171) * (P.field171 + 1) ^ 4 +
    P.r k field103 * (P.T + P.r k field103 + 1) * (P.w + P.r k field103 + 1) + P.h₀ + card (P.finPowDefEq k ε ψ cn).fn3 + P.T) ≤ P.y := by
  tac
  tac3 h
theorem mul_field_mul_pow_add_one_mul : 3 * P.field112 * P.T ^ 2 + (P.H + 1) * (P.p k field103).α + P.T ≤ 2 ^ (P.l + 1) * P.field65 := by
  have := h.lePow_field_add_mul
  tac5 h
  tac3 h
theorem div_add_one_le : P.h / P.D + 1 ≤ P.c₁ := le110 (h.lePow_div_add.add .one_one) h.powerOf.c₁.lo (by aux476 h)
theorem add_card_finPow_finAbbrev : (P.k₀ + card (P.finPowDefEq k ε ψ cn).finAbbrevEqFinBool * 2 ^ (P.l + 1) + card (P.finPowDefEq k ε ψ cn).finAddOneFinAbbrev * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  tac
  tac3 h
theorem card_mul_card_finPow : card P.fn293 * (card (P.finPowMulAdd k) * 2 ^ (P.l + 1) + P.mulAddMul k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  tac2 h
  tac3 h
theorem add_mul_add_le2 : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  tac5 h
  tac3 h
theorem pre_add_pre_add : ((P.pre k).S + (P.pre k).cm + (P.p k field103).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  have := h.lePow_pre_add_mul4; have := h.lePow_pre_add_mul3; have := h.lePow_field_add_mul_add_mul; have := h.lePow_div_add
  tac_cases_hoice h
  tac3 h
theorem add_mul_add_le3 : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  have : Pred53 P.h (g.Ω + 22 * g.ζ + P.T) := (h.powerOf.h₀.lo.mul (.pow7 _)).aux217 (h.h ▸ Nat.le_succ _)
  tac5 h
  tac3 h
theorem mul_field_mul_pow : 64 * P.r k field103 * 2 ^ (card (P.finPowDefEq k ε ψ cn).finAddOneFinAbbrev * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  refine le110 (((LePowDef.lePow_ofNat _ : LePowDef 64 64).mul h.lePow_field_mul).mul (.pow7 _)) (.pow7 _) ?_
  tac
  tac3 h
theorem mul_field_mul_add : 4 * P.r k field103 * (2 * (P.D * P.h) + 1) ^ P.r k field103 *
    2 ^ ((P.k₀ + card (P.finPowDefEq k ε ψ cn).finAbbrevEqFinBool * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k field103 + card (P.finPowDefEq k ε ψ cn).finAddOneFinAbbrev * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  tac
  have range : LePowDef (2 * (P.D * P.h) + 1) P.w := by tac_apply_w h
  have count : LePowDef (P.h + P.r k field103 + card (P.finPowDefEq k ε ψ cn).finAddOneFinAbbrev * 2 ^ P.l * 2 ^ P.T + 9) P.w := by tac_apply_w h
  refine lt7 (((((LePowDef.lePow_ofNat _ : LePowDef 4 4).mul h.lePow_field_mul).mul (range.pow _)).mul (.pow7 _)).mul count) (.pow7 _) ?_
  tac3 h
end

theorem eqOne_finPow_eqEq_field (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : EqOneAdd (P.finPowDefEq k ε ψ cn) (P.eqEqAddOneAdd k field103 φ) (P.Struct60 k) (P.p k field103) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k field103) P.h P.h₀ P.field112 (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.mulAddMul k)
    P.g P.m₁ P.m₃ P.field171 P.w P.field90 where
  hr := rfl
  hh := h.h
  H0 := by simp [Lam.Struct60]
  H1 := struct_eq le_rfl
  H2 := struct_eq (Nat.le_sub_one_of_lt addOne_lt_field)
  Hw := h.struct_lt_pow
  ok := h.eqEq_field_isValid_zero hφ
  mulPowLe2 := h.card_eqEq_field_mul φ
  mulPow2 := lt7 (LePowDef.one_one2.mul h.powerOf.D.up) (.pow7 _) (by have := h.sc.kt; aux476 h)
  cells := h.addOneLePow2
  powLe := h.powLe
  le3 := h.le10
  x1 := h.add_one_mul_card ε ψ cn
  field104 := h.fieldLePow
  faces := h.field_le_card_finPow ε ψ cn
  size := h.mul_field_mul_pow2 ε ψ cn
  powMulField := h.pow_mul_field_add
  eq44 := h.aux499 ε ψ cn
  mulPowAdd2 := h.mul_field_mul_pow_add_one_mul
  c1 := h.div_add_one_le
  g1 := h.add_card_finPow_finAbbrev ε ψ cn
  cardMulCardMulPow := h.card_mul_card_finPow
  addMulAddLe := h.add_mul_add_le2
  addMulPowAddDiv := h.pre_add_pre_add
  addMulAdd6 := h.add_mul_add_le3
  acc := h.mul_field_mul_pow ε ψ cn
  mul2 := h.mul_field_mul_add ε ψ cn

end CoreLib.Counting.Choice
