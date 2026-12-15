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

theorem oneLe7 : 1 ≤ P.I₂ := by aux476 h
theorem addLePow : P.α k + 3 ≤ 2 ^ P.I₂ := by
  tac2 h
  tac3 h
theorem oneLeField2 : 1 ≤ P.field46 := h.powerOf.field46.lo.aux9
theorem mulFieldLeField : k.K * P.field46 ≤ P.field83 := by
  tac2 h
  tac3 h
theorem mulFieldAddFieldPow : k.n₀ * (P.field46 + P.field83) ^ 3 ≤ P.field85 := by
  tac2 h
  tac3 h
theorem fieldDvdPow : P.field85 ∣ 2 ^ P.l₂ := by
  rw [h.powerOf.field85]
  exact pow_dvd_pow _ (by aux476 h)
theorem mulFieldLePow : k.K * P.field85 ≤ 2 ^ P.l₂ := by
  tac2 h
  tac3 h
theorem mulFieldAddFieldMul : k.K * (P.field46 + P.field83) * P.field85 ≤ P.D₁ := by
  tac2 h
  tac3 h
theorem oneLe4 : 1 ≤ P.γ₂ := h.powerOf.γ₂.lo.aux9
theorem lePow6 : P.γ₂ ≤ 2 ^ P.I₂ := by
  tac2 h
  tac3 h
theorem addMulPowAddMul : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.field95 := by
  rw [h.lin.field95]
  tac2 h
  tac3 h
theorem oneLe8 : 1 ≤ P.y₂ k := h.pred_add_one.aux9
theorem cardBoolCubeLe : card (P.boolCubeAddOne k) ≤ P.y₂ k := by
  tac2 h
  tac3 h
theorem addPowMulPowMul : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  tac2 h
  tac3 h
theorem powMulLe : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  tac2 h
  tac3 h
theorem addMulPowMulPowMul : P.c₂ + P.W₀ * 2 ^ P.T * P.powMulDefMulAddEq k * (4 * (k.K * 2 ^ P.l₂ * dimOf (2 ^ P.l₂)) + 3) + P.s ≤ P.field81 := by
  tac2 h
  tac3 h
theorem mulPowFieldStructFieldMul : (mulPowDiv k.K P.field46 P.field83 P.l₂).Struct11 P.field81 (P.W₀ * 2 ^ P.T * P.powMulDefMulAddEq k) P.σ₂ := by
  have : Pred53 (P.field46 * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    (h.powerOf.field46.lo.mul (.pow7 _)).aux104 h.pred_field.K h.K (by aux476 h)
  have : Pred53 (P.field83 * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    (h.powerOf.field83.lo.mul (.pow7 _)).aux104 h.pred_field.K h.K (by aux476 h)
  simp only [AbbrevTriEq.Struct11, mulPowDiv]
  tac2 h
  constructor <;> tac3 h
theorem mulAddMulAddMul2 :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.boolCubeAddOne k) * 2 ^ P.T₂)) ≤ P.field110 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  tac2 h
  tac3 h
theorem mulPowMulLeField : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.field89 * 2 ^ (k.a * P.I₂ + 1) := by
  tac2 h
  tac3 h
theorem mulPowMulAddOne2 : ∀ b, 2 * (P.fn276 b * (2 ^ (k.a * P.I₂ + 1) + card (P.predMulAdd k)) + P.powAddMul k + 1) ≤ 2 ^ P.Λ := by
  tac2 h
  rintro (_ | _) <;> simp only [Lam.fn276, Bool.cond_false, Bool.cond_true] <;> tac3 h
theorem powMulLtPow : P.powMulDefMulAddEq k < 2 ^ P.Λ := by
  tac2 h
  tac3 h
theorem lePow2 : P.q₂ k ≤ 2 ^ P.Λ := by
  tac2 h
  tac3 h
theorem mulLeMulFieldMul : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.field54 * 2 ^ P.T) := by
  tac2 h
  tac3 h
theorem addFieldAddOneMul : (P.W₀ + P.field54 + 1) * P.T ^ 5 ≤ P.x₂ := by
  tac2 h
  tac3 h
theorem lePow : P.x₂ ≤ 2 ^ P.T := by
  tac2 h
  tac3 h
theorem mulPowMulLePow : P.W₀ * P.powMulDefMulAddEq k ≤ 2 ^ P.T := by
  tac2 h
  tac3 h
theorem addCardMulMulPowLe : P.c + P.cardMulCard k * 2 ^ P.T ≤ P.c₂ := by
  tac2 h
  tac3 h

theorem spread : P.D₁ * P.mulAddMulPowMul k + P.mulAddMulPowMul k < 2 ^ P.d := by
  tac2 h
  tac3 h
theorem pow_le7 : 2 ^ P.d ≤ P.D := h.powerOf.D.lo
theorem card_predMul_add_addOne : card (P.predMulAdd k) + (P.addOneMulDefStruct k + 1) * (P.d + 1) + 3 ≤ P.field13 := by
  have := h.lePow_addOne_mul_add
  tac2 h
  tac3 h
theorem mulMulAddLeMulPow : 2 * P.mulAddMulDefCardMul ≤ P.W₃ * 2 ^ (2 * P.field13) := by
  have := h.sc.w₃
  exact le110 (LePowDef.one_one2.mul h.lePow_mulAdd_add_mul) (h.powerOf.W₃.lo.mul (.pow7 _)) (by aux476 h)
theorem addCardMulAddMulPow : P.c + (P.cardMulCard k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.mulAddMulDefCardMul * P.field13 + 1) * 2 ^ P.T + P.s ≤ P.field81 := by
  have := h.lePow_add_mul3
  tac2 h
  tac3 h

end CoreLib.Counting.Choice
