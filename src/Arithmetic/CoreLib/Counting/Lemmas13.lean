module

public import Arithmetic.CoreLib.Counting.LePowPreAddMul

@[expose] public section

namespace CoreLib.Counting.Choice
open Log2 NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)

variable {k : Zero5} {field103 : StructureLamC₀'} {P : Lam} {g : StructureMulEqZero} (h : Choice k field103 P g)
include h

theorem oneLe10 : 1 ≤ P.I₁ := by aux476 h
theorem zeroAddLePow : 0 + 3 ≤ 2 ^ P.I₁ := by
  tac2 h
  tac3 h
theorem oneLe : 1 ≤ P.Co := h.powerOf.Co.lo.aux9
theorem mulLeField : k.K * P.Co ≤ P.field92 := by
  tac2 h
  tac3 h
theorem mulAddFieldPowLe : k.n₀ * (P.Co + P.field92) ^ 3 ≤ P.no := by
  tac2 h
  tac3 h
theorem dvdPowAddOne : P.no ∣ 2 ^ (P.l + 1) := by
  rw [h.powerOf.no]
  exact pow_dvd_pow _ (by aux476 h)
theorem mulLePowAddOne : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  tac2 h
  tac3 h
theorem mulAddFieldMulLe : k.K * (P.Co + P.field92) * P.no ≤ P.D₁ := by
  tac2 h
  tac3 h
theorem oneLe9 : 1 ≤ P.γ₁ := h.powerOf.γ₁.lo.aux9
theorem lePow4 : P.γ₁ ≤ 2 ^ P.I₁ := by
  tac2 h
  tac3 h
theorem addMulLtPow : 6561 + k.a * P.I₁ < 2 ^ P.field145 := by
  tac2 h
  tac3 h
theorem powMulAddOneMul : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  tac2 h
  tac3 h
theorem addMulAddLe2 : 6561 + k.a * P.I₁ + P.field145 ≤ P.q₁ := by aux476 h
theorem zeroAddLe : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.add4
  aux476 h
theorem addOneLe : P.l + 1 ≤ P.q₁ := by aux476 h
theorem powAddOneMulAdd : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.field65) ≤ P.y := by
  tac2 h
  tac3 h
theorem zeroAddPowMulPow : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  tac2 h
  tac3 h
theorem powMulLe2 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  tac2 h
  tac3 h
theorem addOneMulPowMul :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * dimOf (2 ^ (P.l + 1))) + 3) + P.s ≤ P.field88 := by
  tac2 h
  tac3 h
theorem mulPowFieldAddOneStruct : (mulPowDiv k.K P.Co P.field92 (P.l + 1)).Struct11 P.field88 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have : Pred53 (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    (h.powerOf.Co.lo.mul (.pow7 _)).aux104 h.pred_field.K h.K (by aux476 h)
  have : Pred53 (P.field92 * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    (h.powerOf.field92.lo.mul (.pow7 _)).aux104 h.pred_field.K h.K (by aux476 h)
  simp only [AbbrevTriEq.Struct11, mulPowDiv]
  tac2 h
  constructor <;> tac3 h
theorem mulAddMulAddMul : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.field65) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.fn293) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  tac2 h
  tac3 h
theorem oneLe2 : 1 ≤ P.y := h.powerOf.y.lo.aux9
theorem zeroLt4 : 0 < P.D₁ := h.powerOf.D₁.lo.aux9
theorem le261 : P.D₁ ≤ P.D := by
  tac2 h
  tac3 h
theorem le_field3 : P.h ≤ P.field88 := by
  tac2 h
  tac3 h
theorem field_le_field : P.field88 ≤ P.field81 := by
  tac2 h
  tac3 h

theorem fn72 : 0 < P.q := h.powerOf.q.lo.aux9
theorem field51 : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  tac2 h
  tac3 h
theorem addOneMulAddField : (P.H + 1) * P.π + P.field99 * 2 + P.field65 ≤ 2 ^ P.T := by
  tac2 h
  tac3 h
theorem mulLogAddOneMul : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.field70 := by
  have : LePowDef (Nat.log 2 P.q + 1) g.ν := h.small ((Nat.succ_le_succ h.powerOf.q.up.log_le).trans (by aux476 h))
  tac2 h
  tac3 h
theorem fieldLeAddOneMul : P.field70 ≤ (P.H + 1) * P.π := by
  tac2 h
  tac3 h
theorem addOneLePow2 : P.H + 1 ≤ 2 ^ P.b := by
  tac2 h
  tac3 h
theorem le10 : P.b ≤ P.T := by aux476 h
theorem powLe : 10 ^ 8 ≤ P.T := by
  tac2 h
  tac3 h
theorem mulPowLe2 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  tac2 h
  tac3 h
theorem mulPow2 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.field99 * 2 ^ P.T) := by
  tac2 h
  tac3 h
theorem cardFinPowLePow : card (P.finPowMulAdd k) ≤ 2 ^ P.T := by
  tac2 h
  tac3 h
theorem addMulAddFieldAdd : (P.k₀ + k.e * P.I₁ + P.field99 + P.field65 + (P.H + 1) * (P.π + card P.fn293 *
      (2 ^ (k.a * P.I₁ + 1) + card (P.predMulAddOneMul k) + card (P.finPowMulAdd k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.field145 +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.field112 := by
  tac2 h
  tac3 h
theorem fieldLePow : P.field112 ≤ 2 ^ P.T := by
  tac2 h
  tac3 h

end CoreLib.Counting.Choice
