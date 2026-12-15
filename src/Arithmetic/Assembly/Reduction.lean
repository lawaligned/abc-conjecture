import Arithmetic.ExplicitBounds.NSFactPrimeLt.FactPrime
import Arithmetic.ExplicitBounds.NSMulDefLe.RatToInt
import Arithmetic.Assembly.CriterionBoundLiftBoundLe
import Arithmetic.Assembly.Lemmas
import Arithmetic.Assembly.ThresholdLeTower
import Arithmetic.Assembly.RulesEqMap
import Arithmetic.Assembly.ThresholdLePow
import Arithmetic.AuxPoly.FactPrime12
import Arithmetic.DimCount.FactPrimePowSubAuxDegree
import Arithmetic.AbcStatement.Inequality

namespace Arithmetic2.Assembly

variable (arg55 : TransferProp transferBound) (lifts : E.Lifting.Lifts)
include arg55 lifts

theorem intCriterion_holds : AbcSetup.HoldsWithBound IntCriterion (criterionBound liftBound) :=
  intCriterion_of_parts AuxPoly.factPrime100 @arg55 transferProp ExplicitBounds2.NSFactPrimeLt.factPrime9 ExplicitBounds2.NSMulDefLe.ratToInt
    (zeroLt20 zeroLt31 (liftsImp @lifts))

theorem abc_of_reduction
    (field23 : ∀ B, AbcSetup.HoldsWithBound IntCriterion B → ∀ j, 2 ≤ j → AbcSetup.AbcBeyond j (AbcSetup.threshold B j))
    (size : AbcSetup.SizeBound) (nat : AbcSetup.BeyondToUniform) (h : AbcSetup.BeyondToTripleLog) :
    AbcStatement2.AbcInequality2 ∧ AbcStatement2.AbcTripleLog :=
  have above := field23 _ (intCriterion_holds @arg55 @lifts)
  ⟨abc_of_beyond above (threshold_le_tower size threshold_le_pow) nat, fun a b c ha hb hab e hc hl => by
    simpa using tripleLog_of_beyond above (threshold_le_tower size threshold_le_pow) h a b c ha hb hab e hc (by simpa using hl)⟩

theorem predOne (tower2 : CriterionBoundLiftBoundLe) : AbcStatement2.PredOneDivAddOne := fun d t F _ _ hF x h0 h1 =>
  (pred_one_div_add_one_addOne (DimCount.factPrime_powSub_auxDegree AuxPoly.elim) (intCriterion_holds @arg55 @lifts) d t F hF x h0
    h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (tower2 d t))
      (zero_le_one.trans (ExplicitBounds2.one_le_oneAdd3 F))))

end Arithmetic2.Assembly
