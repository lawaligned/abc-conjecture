module

public import Arithmetic.CoreLib.Counting.StructureLamC
import Arithmetic.CoreLib.Counting.PrimeWindowEqAdd
import Arithmetic.CoreLib.Counting.CardPredMulAddAddOne
import Arithmetic.CoreLib.Counting.Lemmas6
import Arithmetic.CoreLib.Counting.PreAddPreAdd

@[expose] public section

namespace CoreLib.Counting

private theorem Choice.aux19 {k : Zero5} {field103 : StructureLamC₀'} {P : Lam} {g : StructureMulEqZero} (h : Choice k field103 P g) : Struct39 k field103 P :=
  ⟨h.oneLe10, h.zeroAddLePow, h.oneLe, h.mulLeField, h.mulAddFieldPowLe, h.dvdPowAddOne, h.mulLePowAddOne, h.mulAddFieldMulLe, h.oneLe9, h.lePow4, h.addMulLtPow, h.powMulAddOneMul, h.addMulAddLe2, h.zeroAddLe, h.addOneLe, h.powAddOneMulAdd, h.zeroAddPowMulPow,
    h.powMulLe2, h.addOneMulPowMul, h.mulPowFieldAddOneStruct, h.mulAddMulAddMul, h.oneLe2, h.zeroLt4, h.le261, h.le_field3, h.field_le_field, h.fn72, h.field51, h.addOneMulAddField, h.mulLogAddOneMul, h.fieldLeAddOneMul, h.addOneLePow2, h.le10, h.powLe, h.mulPowLe2,
    h.mulPow2, h.cardFinPowLePow, h.addMulAddFieldAdd, h.fieldLePow, h.oneLe7, h.addLePow, h.oneLeField2, h.mulFieldLeField, h.mulFieldAddFieldPow, h.fieldDvdPow, h.mulFieldLePow, h.mulFieldAddFieldMul, h.oneLe4, h.lePow6, h.addMulPowAddMul, h.oneLe8, h.cardBoolCubeLe, h.addPowMulPowMul,
    h.powMulLe, h.addMulPowMulPowMul, h.mulPowFieldStructFieldMul, h.mulAddMulAddMul2, h.mulPowMulLeField, h.mulPowMulAddOne2, h.powMulLtPow, h.lePow2, h.mulLeMulFieldMul, h.addFieldAddOneMul, h.lePow, h.mulPowMulLePow, h.addCardMulMulPowLe, h.spread, h.pow_le7, h.card_predMul_add_addOne, h.mulMulAddLeMulPow,
    h.addCardMulAddMulPow, h.one_le24, h.field104, h.mulAddC₀'PowLe, h.leMulPow, h.zeroLt5, h.le11, h.mulLeMulPow, h.mulPowLe, h.mulPowMulAddMul2, h.addC₀'AddMulLe, h.addPowLePowAdd, h.cardMulCardFinPowAdd, h.powMulDivAddMul, h.mulLe4, h.mulLePow, h.addPowLePowMul,
    h.addFieldMulPowMulLe, h.powMulDivAddMul2, h.fieldLe, h.fieldPowLePow, h.le23, h.logAddPowLeLam, h.mulAddLogAddPow, h.mulPowMulFieldMul, h.powDivAddMulField, h.mulLe3, h.powMulLamMulLe, h.leField, h.eqOne_finPow_eqEq_field⟩

set_option linter.unusedVariables false in
theorem struct_field (k : Zero5) (h1 : 1 ≤ k.a) (h2 : 1 ≤ k.e) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ field103 : StructureLamC₀', field103.e' = e' →
    0 < field103.K → ∃ P, Struct39 k field103 P := by
  obtain ⟨e', x2, H⟩ := of_exists5 k h1 h3
  refine ⟨e', x2, fun field103 he _ => ?_⟩
  obtain ⟨P, g, h⟩ := H field103 he
  exact ⟨P, h.aux19⟩

end CoreLib.Counting
