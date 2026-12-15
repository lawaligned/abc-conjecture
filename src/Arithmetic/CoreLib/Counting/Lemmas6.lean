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

theorem one_le24 : 1 ≤ P.C₀ := h.powerOf.C₀.lo.aux9
theorem field104 : 32 * (field103.x + 1 + 1) * (P.C₀ + field103.β) ≤ P.C₀' := by
  tac2 h
  tac3 h
theorem mulAddC₀'PowLe : field103.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  tac2 h
  tac3 h
theorem leMulPow : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  tac2 h
  tac3 h
theorem zeroLt5 : 0 < P.n := h.powerOf.n.lo.aux9
theorem le11 : P.n ≤ P.T := by
  tac2 h
  tac3 h
theorem mulLeMulPow : 256 * field103.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  tac2 h
  tac3 h
theorem mulPowLe : 512 * field103.C ^ 2 ≤ P.C₀ := by
  tac2 h
  tac3 h
theorem mulPowMulAddMul2 : 256 * field103.C ^ 2 * (field103.x + 2) * (P.C₀ + field103.β) ≤ P.C₀' := by
  tac2 h
  tac3 h
theorem addC₀'AddMulLe : (P.C₀ + P.C₀' + field103.β) * P.n ≤ P.D := by
  tac2 h
  tac3 h
theorem addPowLePowAdd : (P.T + P.T + P.T) ^ field103.C₂ ≤ 2 ^ (P.l + 1) := le110 (h.lePow_add_mul.pow _) (.pow7 _) (by rw [h.lin.l]; omega)
theorem cardMulCardFinPowAdd : (card P.fn293 * card (P.finPowMulAdd k) + (P.π + (P.field70 + (P.field99 * 2 + P.field65)))) * 2 ^ (P.l + 1) ≤ P.v := by
  tac2 h
  tac3 h
theorem powMulDivAddMul : 2 ^ (3 * P.T / 4 + field103.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  have := h.sc.add4
  exact le110 ((LePowDef.pow7 _).mul (.pow7 _)) h.powerOf.v.lo (by aux476 h)
theorem mulLe4 : field103.C₂ * P.v₀ ≤ P.v := by
  tac2 h
  tac3 h
theorem mulLePow : field103.C₂ * P.v ≤ 2 ^ P.T := by
  tac2 h
  tac3 h
theorem addPowLePowMul : (P.T + P.T + P.T) ^ field103.C₂ ≤ P.powMulAddPowAdd k := le110 (h.lePow_add_mul.pow _) pred_powMul_add_one (by rw [h.lin.l]; omega)
theorem addFieldMulPowMulLe : (P.W₀ + P.field54) * P.powMulAddPowAdd k ≤ P.v := by
  tac2 h
  tac3 h
theorem powMulDivAddMul2 : 2 ^ (3 * P.T / 4 + field103.C₂) * P.powMulAddPowAdd k ≤ P.v := by
  have := h.sc.add4
  exact le110 ((LePowDef.pow7 _).mul h.lePow_powMul_add_one_add_mul) h.powerOf.v.lo (by aux476 h)
theorem fieldLe : P.field13 ≤ P.T := by aux476 h
theorem fieldPowLePow : P.field13 ^ 2 ≤ P.z ^ field103.e' := le110 (h.powerOf.field13.up.pow _) (h.powerOf.z.lo.pow _) h.sc.τ
theorem le23 : field103.C₃ ≤ P.z := by
  tac2 h
  tac3 h
theorem logAddPowLeLam : (Nat.log 2 P.T + 2) ^ field103.C₃ ≤ P.lam := le110 (h.lePow_log_add.pow _) h.powerOf.lam.lo h.sc.ζ
theorem mulAddLogAddPow : field103.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  tac2 h
  tac3 h
theorem mulPowMulFieldMul : P.W₃ * 2 ^ (2 * P.field13) * (P.field13 + 1) ≤ P.v := by
  have := h.sc.w₃
  exact le110 ((h.powerOf.W₃.up.mul (.pow7 _)).mul (h.powerOf.field13.up.add .one_one)) h.powerOf.v.lo (by aux476 h)
theorem powDivAddMulField : 2 ^ (P.T / 2 + 2 * P.field13 + P.kt) * P.T ^ field103.C₃ ≤ P.v := by
  have := h.sc.add4
  have := h.sc.kt
  exact le110 ((LePowDef.pow7 _).mul ((h.lePow_add_mul.aux217 (by omega)).pow _)) h.powerOf.v.lo (by aux476 h)
theorem mulLe3 : field103.C₃ * P.v₀ ≤ P.v := by
  tac2 h
  tac3 h
theorem powMulLamMulLe : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  tac2 h
  tac3 h
theorem leField : 2 ≤ P.field13 := by aux476 h

end CoreLib.Counting.Choice
