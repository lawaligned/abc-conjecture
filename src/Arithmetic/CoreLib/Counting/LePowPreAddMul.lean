module

public import Arithmetic.CoreLib.Counting.LePowCardPredMulAdd

@[expose] public section

namespace CoreLib.Counting.Choice
open Log2 NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)

variable {k : Zero5} {field103 : StructureLamC₀'} {P : Lam} {g : StructureMulEqZero} (h : Choice k field103 P g)
include h

theorem lePow_add3 : LePowDef P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold Lam.n₁
  tac5 h
  tac_apply_w h
theorem pred_add3 : Pred53 P.n₁ (g.Γ + g.p + P.T) := by
  have : Pred53 (0 + 3) 0 := .aux256 (by omega)
  unfold Lam.n₁
  tac5 h
  tac_apply_w2 h
theorem lePow_add_one_add : LePowDef (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold Lam.y₂
  tac5 h
  tac_apply_w h
theorem pred_add_one : Pred53 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  have : Pred53 (k.a * P.I₁ + 2) 0 := .aux256 (by omega)
  have : Pred53 P.q₁ 0 := .aux256 (by aux476 h)
  have := Pred53.dimOf (2 ^ (P.l + 1))
  unfold Lam.y₂
  tac5 h
  tac_apply_w2 h
theorem lePow_mulAdd_add_one : LePowDef (P.mulAddMul k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold Lam.mulAddMul
  tac5 h
  tac_apply_w h

theorem lePow_add_one_add2 : LePowDef (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.lePow_add_one_add
  unfold Lam.n₂
  tac5 h
  tac_apply_w h
theorem pred_add_one_add : Pred53 (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  have := h.pred_add_one
  have : Pred53 (P.α k + 3) 0 := .aux256 (by omega)
  unfold Lam.n₂
  tac_apply_w2 h
theorem lePow_powMul_add_one : LePowDef (P.powMulDefMulAddEq k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.lePow_add_one_add2
  unfold Lam.powMulDefMulAddEq
  tac_apply_w h
theorem lePow_mulAdd_add : LePowDef (P.mulAddMulPowMul k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold Lam.mulAddMulPowMul
  tac5 h
  tac_apply_w h
theorem lePow_add2 : LePowDef (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold Lam.q₂
  tac5 h
  tac_apply_w h
theorem lePow_powAdd_add_one : LePowDef (P.powAddMul k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.lePow_card_boolCube_add
  unfold Lam.powAddMul
  tac_apply_w h
theorem lePow_powMul_add_one_add_mul : LePowDef (P.powMulAddPowAdd k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  have := h.lePow_powAdd_add_one
  have := h.lePow_powMul_add_one
  unfold Lam.powMulAddPowAdd
  tac_apply_w h
omit h in
theorem pred_powMul_add_one : Pred53 (P.powMulAddPowAdd k) (P.l + 1) := by
  unfold Lam.powMulAddPowAdd Lam.powAddMul
  exact pred_card_boolCube_add.aux217 ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_add_left ..))
theorem lePow_dimOf_powMul_mul : LePowDef (dimOf (P.powMulAddPowAdd k)) (3 * g.ν) := h.lePow_powMul_add_one_add_mul.dimOf (h.small (by aux476 h))
theorem lePow_false_add_one : LePowDef (P.fn65 k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  have := h.lePow_add2; have := h.lePow_powMul_add_one; have := h.lePow_card_predMul_add; have := h.lePow_powAdd_add_one
  simp only [Lam.fn65, Lam.fn276, Bool.cond_false]
  tac5 h
  tac_apply_w h
theorem lePow_true_add_one : LePowDef (P.fn65 k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  have := h.lePow_add2; have := h.lePow_powMul_add_one; have := h.lePow_card_predMul_add; have := h.lePow_powAdd_add_one
  simp only [Lam.fn65, Lam.fn276, Bool.cond_true]
  tac5 h
  tac_apply_w h
theorem lePow_mulAdd_add_mul : LePowDef P.mulAddMulDefCardMul (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold Lam.mulAddMulDefCardMul
  tac5 h
  tac_apply_w h
theorem lePow_cardMul_add_mul : LePowDef (P.cardMulCard k) (g.Ω + g.ζ + 3 * g.ν) := by
  have := h.eqPow_card_add; have := h.lePow_card_finPow_add_mul
  unfold Lam.cardMulCard
  tac_apply_w h

macro "tac2 " h:ident : tactic => `(tactic|
  (tac5 $h
   have := Choice.lePow_card_finPow_add_mul $h; have := Choice.lePow_card_predMul_mul $h; have := Choice.lePow_card_boolCube_add $h; have := Choice.lePow_card_predMul_add $h
   have := Choice.eqPow_card_add $h; have := Choice.lePow_add3 $h; have := Choice.pred_add3 $h; have := Choice.lePow_add_one_add $h
   have := Choice.pred_add_one $h; have := Choice.lePow_mulAdd_add_one $h; have := Choice.lePow_add_one_add2 $h; have := Choice.pred_add_one_add $h
   have := Choice.lePow_powMul_add_one $h; have := Choice.lePow_mulAdd_add $h; have := Choice.lePow_add2 $h; have := Choice.lePow_powAdd_add_one $h
   have := Choice.lePow_powMul_add_one_add_mul $h; have := Choice.lePow_mulAdd_add_mul $h; have := Choice.lePow_cardMul_add_mul $h))

theorem lePow_add_mul4 : LePowDef (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  have := h.lePow_false_add_one; have := h.lePow_true_add_one
  simp only [Lam.p₂]
  tac2 h
  tac_apply_w h
theorem lePow_add_mul2 : LePowDef (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [Lam.p₂]
  tac2 h
  tac_apply_w h
theorem lePow_add_mul3 : LePowDef (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [Lam.p₂]
  tac2 h
  tac_apply_w h
theorem lePow_pre_add_mul3 : LePowDef (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  change LePowDef (0 + (0 + P.mulAddMulDefCardMul * P.field13)) _
  tac2 h
  tac_apply_w h
theorem lePow_pre_add_mul2 : LePowDef (P.pre k).s (g.Ω + 4 * g.ζ) := by
  have := h.lePow_add_mul4
  change LePowDef (P.cardMulCard k + ((P.p₂ k).s + 10 * (P.mulAddMulDefCardMul * P.field13 + 1))) _
  tac2 h
  tac_apply_w h
theorem lePow_pre_add_mul : LePowDef (P.pre k).α (g.w₀ + 9 * g.τ) := by
  have := h.lePow_add_mul2
  change LePowDef (0 + ((P.p₂ k).α + 0)) _
  tac_apply_w h
theorem lePow_pre_add_mul4 : LePowDef (P.pre k).S (g.Ω + 4 * g.ζ) := by
  have := h.lePow_add_mul3
  change LePowDef (P.cardMulCard k + ((P.p₂ k).S + (P.mulAddMulDefCardMul * P.field13 + 1))) _
  tac2 h
  tac_apply_w h

theorem lePow_field_f670928_add : LePowDef (P.p k field103).f670928 (g.ζ + g.ν) := by
  change LePowDef (3 * P.Def2 + 0 + (3 * P.Def2 + 0 + P.lam) + 0) _
  tac5 h
  tac_apply_w h
theorem lePow_field_add_mul_add_mul : LePowDef (P.p k field103).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  have := h.lePow_pre_add_mul4; have := h.lePow_pre_add_mul3; have := h.lePow_dimOf_powMul_mul
  change LePowDef (field103.C₂ * field103.K * P.Def2 * P.v * dimOf (2 ^ (P.l + 1)) + 0 + (field103.C₂ * field103.K * P.Def2 * P.v * dimOf (P.powMulAddPowAdd k) + 0 +
    P.z ^ 2 * P.lam * field103.K * P.v) + ((P.pre k).S + (P.pre k).cm)) _
  tac5 h
  tac_apply_w h
theorem lePow_field_add_mul3 : LePowDef (P.p k field103).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  have := h.lePow_pre_add_mul4; have := h.lePow_pre_add_mul2; have := h.lePow_dimOf_powMul_mul
  change LePowDef (field103.C₂ * field103.K * P.Def2 * P.v * dimOf (2 ^ (P.l + 1)) + 0 + (field103.C₂ * field103.K * P.Def2 * P.v * dimOf (P.powMulAddPowAdd k) + 0 +
    P.z ^ 2 * P.lam * field103.K * P.v * (P.kt + 1) ^ 2) + ((P.pre k).s + (P.pre k).S)) _
  tac5 h
  tac_apply_w h
theorem lePow_field_add_mul : LePowDef (P.p k field103).α (g.p + 12 * g.τ) := by
  have := h.lePow_pre_add_mul
  have : LePowDef (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) := (h.powerOf.v.up.aux104 (.pow7 _)).mono (by aux476 h)
  have : LePowDef (P.v / P.powMulAddPowAdd k) (g.p + 5 * g.ζ) := (h.powerOf.v.up.aux104 pred_powMul_add_one).mono (by aux476 h)
  change LePowDef (0 + P.v / 2 ^ (P.l + 1) * (P.T + P.T + P.T) ^ 11 + (0 + P.v / P.powMulAddPowAdd k * (P.T + P.T + P.T) ^ 11 + 0) +
    (P.pre k).α) _
  tac5 h
  tac_apply_w h
theorem lePow_field_add_mul2 : LePowDef (P.p k field103).S (g.Ω + 9 * g.ζ) := by
  change LePowDef (field103.C₂ * P.Def2 * P.v + 0 + (field103.C₂ * P.Def2 * P.v + 0 + P.z ^ 2 * P.lam * P.v) + 0) _
  tac5 h
  tac_apply_w h

theorem lePow_addOne_mul_add : LePowDef (P.addOneMulDefStruct k) (10 * g.ζ + 3 * g.ν) := by
  unfold Lam.addOneMulDefStruct Lam.i₁ Lam.k₁
  tac5 h
  tac_apply_w h
theorem lePow_field_mul : LePowDef (P.r k field103) (12 * g.ζ) := by
  have := h.lePow_addOne_mul_add; have := h.lePow_field_f670928_add
  unfold Lam.r
  tac5 h
  tac_apply_w h

end CoreLib.Counting.Choice
