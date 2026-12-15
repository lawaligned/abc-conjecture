import Arithmetic.Assembly.Reduction
import Arithmetic.Assembly.TransferHolds
import Arithmetic.Assembly.CriterionBoundLiftBoundLePowMulPowMul
import Arithmetic.E.Lifting.LiftsHold
import Arithmetic.ExplicitBounds.Abc.FactPrime5
import Arithmetic.ExplicitBounds.Abc.SmallPolys
import Arithmetic.ExplicitBounds.Abc.FactPrime
import Arithmetic.ExplicitBounds.Abc.FactPrime4
import Arithmetic.ExplicitBounds.Abc.FactPrime7
import Arithmetic.ExplicitBounds.Abc.FactPrime2
import Arithmetic.ExplicitBounds.Abc.FactPrime3
import Arithmetic.ExplicitBounds.Abc.SmallPolys2
import Arithmetic.ExplicitBounds.Abc.PowerDecomp2
import Arithmetic.ExplicitBounds.Abc.PowerDecomp
import Arithmetic.ExplicitBounds.Abc.FactPrime6
import Arithmetic.ExplicitBounds.Abc.BeyondToTripleLog
import Arithmetic.ExplicitBounds.Abc.BeyondToUniform
import Arithmetic.ExplicitBounds.Abc.ParamsOk
import Arithmetic.ExplicitBounds.Abc.MainReduction
import Arithmetic.ExplicitBounds.Abc.DimCountHolds
import Arithmetic.ExplicitBounds.Abc.AuxDegreePowLePow

namespace Arithmetic2
open AbcSetup in
theorem Assembly.abc_and_tripleLog : AbcStatement2.AbcInequality2 ∧ AbcStatement2.AbcTripleLog :=
  Assembly.abc_of_reduction @Assembly.transfer_holds @E.Lifting.lifts_hold
    (ExplicitBounds2.Abc.AbcReduction.mainReduction ExplicitBounds2.Abc.AbcReduction.dimCountHolds ExplicitBounds2.Abc.AbcReduction.paramsOk (ExplicitBounds2.Abc.AbcReduction.factPrime94 DimCount.aux455 AuxPoly.elim)
      (ExplicitBounds2.Abc.AbcReduction.smallPolys2 ExplicitBounds2.Abc.AbcReduction.smallPolys (ExplicitBounds2.Abc.AbcReduction.powerDecomp2 ExplicitBounds2.Abc.AbcReduction.powerDecomp)
        (ExplicitBounds2.Abc.AbcReduction.factPrime4 ExplicitBounds2.Abc.AbcReduction.factPrime76 (ExplicitBounds2.Abc.AbcReduction.factPrime61 ExplicitBounds2.Abc.AbcReduction.factPrime76 (ExplicitBounds2.Abc.AbcReduction.factPrime142 ExplicitBounds2.Abc.AbcReduction.factPrime87 ExplicitBounds2.Abc.AbcReduction.factPrime51)))))
    ExplicitBounds2.Abc.AbcReduction.sizeBound2 ExplicitBounds2.Abc.AbcReduction.beyondToUniform ExplicitBounds2.Abc.AbcReduction.beyondToTripleLog

theorem Assembly.intCriterion_holds' : AbcSetup.HoldsWithBound IntCriterion (Assembly.criterionBound Assembly.liftBound) :=
  Assembly.intCriterion_holds @Assembly.transfer_holds @E.Lifting.lifts_hold

theorem abcInequality : AbcStatement2.AbcInequality2 := Assembly.abc_and_tripleLog.1

theorem abcTripleLog : AbcStatement2.AbcTripleLog := Assembly.abc_and_tripleLog.2

theorem predOne2 : AbcStatement2.PredOneDivAddOne :=
  Assembly.predOne @Assembly.transfer_holds @E.Lifting.lifts_hold Assembly.criterionBound2

end Arithmetic2
