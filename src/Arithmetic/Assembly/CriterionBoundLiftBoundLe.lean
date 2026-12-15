import Arithmetic.Assembly.Bounds
import Arithmetic.ExplicitBounds.NSAevalEqAeval.MemNullEqFbarAdd
import Arithmetic.ExplicitBounds.MulAddEqGtLogMax
import Arithmetic.ExplicitBounds.NSZeroLeOne.FieldNumberAddOne
import Arithmetic.ExplicitBounds.NSOneLeOne.Lemmas

namespace Arithmetic2.Assembly
open DimCount

def addMulMulAddPowMul (d t : ℕ) : ℕ := (17 + 3 * NSFactPrimeField.mulAddMulPowAdd d t ^ 2) * d
def mulAddMulPowPowSub (d t : ℕ) : ℕ := ExplicitBounds2.NSOneLeOne.mulAddOne10 (mulPowMulAddDef 4 powSubDefNParamEq auxDegreePowSubNParam d t)
def addMulAddOne (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  B (addMulMulAddPowMul d t) (d + 1) (powSubDefNParamEq (NSFactPrimeField.eq24 4 d t) + 1) (mulAddMulPowPowSub d t)
def addOne3 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  NSFactPrimeField.mulAddMulMulAdd ExplicitBounds2.NSZeroLeOne.addOneMulAdd d t (addMulAddOne B d t) ((addMulAddOne B d t + 1) * mulAddMulPowPowSub d t)

def CriterionBoundLiftBoundLe : Prop := ∀ d t : ℕ, addOne3 (criterionBound liftBound) d t ≤ AbcStatement2.tower2 2 (2500 * 2 ^ d * (t + 2))

theorem pred_one_div_add_one_addOne (hc : FactPrimeTheoremMono 4 powSubDefNParamEq auxDegreePowSubNParam) {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : AbcSetup.HoldsWithBound IntCriterion B)
    (d t : ℕ) : AbcStatement2.Pred7 d (1 / (t + 1)) (addOne3 B d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact pred_zero _ _
  refine NSFactPrimeField.fn43 ExplicitBounds2.NSZeroLeOne.addOneMulAdd ExplicitBounds2.NSZeroLeOne.fieldNumber_addOne ExplicitBounds2.NSAevalEqAeval.aux328 4 _ _ d t _ _ hd (hc (NSFactPrimeField.eq24 4 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := card_finPow_le_mulPow 4 (NSFactPrimeField.eq24 4 d t) (powSubDefNParamEq (NSFactPrimeField.eq24 4 d t)) (auxDegreePowSubNParam (NSFactPrimeField.eq24 4 d t)) hd (le_mulAdd4 d t)
  have hcard : Fintype.card (NSFactPrimeField.FinPowAddOneNamespace (NSFactPrimeField.mulAddMulPowAdd d t)) = 17 + 3 * NSFactPrimeField.mulAddMulPowAdd d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ addMulMulAddPowMul d t := fun c hc =>
    Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))
  have one : 1 ≤ addMulMulAddPowMul d t := le_trans (by omega) (hmul 1 (by norm_num))
  unfold addMulAddOne mulAddMulPowPowSub mulPowMulAddDef
  generalize NSFactPrimeField.mulPowMulAddOne d (NSFactPrimeField.mulAddMulPowAdd d t) 4 (NSFactPrimeField.eq24 4 d t) (powSubDefNParamEq (NSFactPrimeField.eq24 4 d t)) (auxDegreePowSubNParam (NSFactPrimeField.eq24 4 d t)) = k at h1 h2 h3 h4 ⊢
  have hs := ExplicitBounds2.NSOneLeOne.powLe_mulAdd.1 k
  have h6 : k ≤ ExplicitBounds2.NSOneLeOne.mulAddOne10 k := le_trans (by nlinarith) hs
  have hle : addMulMulAddPowMul d t ≤ ExplicitBounds2.NSOneLeOne.mulAddOne10 k := by
    unfold addMulMulAddPowMul
    rw [← hcard]
    calc Fintype.card (NSFactPrimeField.FinPowAddOneNamespace (NSFactPrimeField.mulAddMulPowAdd d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ ExplicitBounds2.NSOneLeOne.mulAddOne10 k := hs
  exact ExplicitBounds2.NSOneLeOne.powLe_mulAdd.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (addMulMulAddPowMul d t) (ExplicitBounds2.NSOneLeOne.mulAddOne10 k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact one) one hle (Nat.succ_pos _) (h4.trans h6) (h3.trans h6))

end Arithmetic2.Assembly
