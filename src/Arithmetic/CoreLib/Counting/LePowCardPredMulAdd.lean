module

public import Arithmetic.CoreLib.Counting.StructureMulEqZero

@[expose] public section

namespace CoreLib.Counting.Choice
open Log2 NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)

variable {k : Zero5} {field103 : StructureLamC₀'} {P : Lam} {g : StructureMulEqZero} (h : Choice k field103 P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : LePowDef x g.ν := h.powerOf.μ.aux217 hx

structure Pred11 (k : Zero5) (field103 : StructureLamC₀') (P : Lam) (g : StructureMulEqZero) : Prop where
  a : LePowDef k.a g.ν
  e : LePowDef k.e g.ν
  K : LePowDef k.K g.ν
  n₀ : LePowDef k.n₀ g.ν
  cp : LePowDef k.cp g.ν
  x : LePowDef field103.x g.ν
  C : LePowDef field103.C g.ν
  C₂ : LePowDef field103.C₂ g.ν
  C₃ : LePowDef field103.C₃ g.ν
  n₄ : LePowDef field103.n₀ g.ν
  β : LePowDef field103.β g.ν
  lePow7 : LePowDef field103.K g.ν
  ζ : LePowDef g.ζ g.ν
  τ : LePowDef g.τ g.ν
  I₁ : LePowDef P.I₁ g.ν
  I₂ : LePowDef P.I₂ g.ν
  l : LePowDef P.l g.ν
  l₂ : LePowDef P.l₂ g.ν
  field145 : LePowDef P.field145 g.ν
  q₁ : LePowDef P.q₁ g.ν
  d : LePowDef P.d g.ν
  Λ : LePowDef P.Λ g.ν

theorem pred_field : Pred11 k field103 P g := by
  have := h.sc.add4
  constructor <;> exact h.small (by aux476 h)

macro "tac_cases_hoice " h:ident : tactic => `(tactic| (cases Choice.powerOf $h; cases Choice.pred_field $h))

theorem pred_zero13 : Pred53 k.K 0 := h.K
theorem lePow_add4 : LePowDef P.T (g.τ + 16) := by
  refine LePowDef.aux217 (y := 16 * P.field13) ?_ (by aux476 h)
  tac_cases_hoice h
  tac_apply_w h
theorem pred75 : Pred53 P.T g.τ := by
  exact h.powerOf.field13.lo.aux217 (by aux476 h)
theorem lePow_add_mul : LePowDef (P.T + P.T + P.T) (2 * g.τ) := by
  have := h.lePow_add4
  tac_cases_hoice h
  tac_apply_w h
theorem log_add_le : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := h.lePow_add4.log_le
  aux476 h
theorem lePow_log_add : LePowDef (Nat.log 2 P.T + 2) g.ν := h.small h.log_add_le
theorem lePow_def : LePowDef P.Def2 g.ν := h.lePow_log_add.aux217 (Nat.le_succ _)
theorem lePow8 : LePowDef P.H P.b := h.powerOf.H.up.aux217 (Nat.le_succ _)
theorem lePow_add_mul_add : LePowDef P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  tac_cases_hoice h
  rw [h.h]
  tac_apply_w h
theorem lePow_mul_add_mul : LePowDef (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  tac_cases_hoice h
  tac_apply_w h
theorem lePow_field : LePowDef P.field95 g.α₀ := by
  have := h.lePow_mul_add_mul
  rw [h.lin.field95]
  tac_cases_hoice h
  tac_apply_w h
theorem lePow_dimOf_pow_add : LePowDef (dimOf (2 ^ (P.l + 1))) (3 * g.ν) := (LePowDef.pow7 _).dimOf (h.small (by aux476 h))
theorem lePow_dimOf_pow_mul : LePowDef (dimOf (2 ^ P.l₂)) (3 * g.ν) := (LePowDef.pow7 _).dimOf (h.small (by aux476 h))

macro "tac5 " h:ident : tactic => `(tactic|
  (tac_cases_hoice $h
   have := Choice.pred_zero13 $h; have := Choice.lePow_add4 $h; have := Choice.pred75 $h; have := Choice.lePow_log_add $h
   have := Choice.lePow_def $h; have := Choice.lePow8 $h; have := Choice.lePow_add_mul_add $h; have := Choice.lePow_mul_add_mul $h
   have := Choice.lePow_field $h; have := Choice.lePow_dimOf_pow_add $h; have := Choice.lePow_dimOf_pow_mul $h))

omit h in
theorem card_boolCube_eq_pow (n : ℕ) : card (BoolCube n) = 2 ^ n := by simp

theorem lePow_card_finPow_add_mul : LePowDef (card (P.finPowMulAdd k)) (g.A₁ + 3 * g.ν) := by
  rw [card_finPow_eq_add le_rfl]
  tac5 h
  tac_apply_w h
theorem lePow_card_predMul_mul : LePowDef (card (P.predMulAddOneMul k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine LePowDef.aux217 ?_ (card_pred_le_add le_rfl)
  tac5 h
  tac_apply_w h
theorem lePow_card_boolCube_add : LePowDef (card (P.boolCubeAddOne k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.lePow_card_finPow_add_mul
  have := h.lePow_card_predMul_mul
  rw [Fintype.card_sum, Fintype.card_prod (P.finPowMulAdd k), card_boolCube_eq_pow]
  tac5 h
  tac_apply_w h
omit h in
theorem pred_card_boolCube_add : Pred53 (card (P.boolCubeAddOne k)) (P.l + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.finPowMulAdd k), card_boolCube_eq_pow, card_finPow_eq_add le_rfl]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left ..)
theorem lePow_card_predMul_add : LePowDef (card (P.predMulAdd k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (finPowOne _ _), card_boolCube_eq_pow, card_finPow_eq_add le_rfl]
  refine LePowDef.aux217 ?_ (Nat.add_le_add_right (card_pred_le_add le_rfl) _)
  tac5 h
  tac_apply_w h
theorem eqPow_card_add : EqPowVariable (card P.fn293) (g.w₀ + P.T₂ + P.l₂) := by
  rw [Fintype.card_prod, card_boolCube_eq_pow, Fintype.card_fin, h.powerOf.W₀, ← pow_add, add_assoc]
  rfl

end CoreLib.Counting.Choice
