import Arithmetic.ExplicitBounds.FinsetImpOne
import Arithmetic.ExplicitBounds.GlobalSystem
import Arithmetic.ExplicitBounds.FinsetMemLog
import Arithmetic.ExplicitBounds.GlobalSystemDegreeFnScaleStructFinsetMem
import Arithmetic.ExplicitBounds.GlobalSystemDegreeFnFinsetPrimesPowDiv

namespace ExplicitBounds2

def OneLeAndFactOne : Prop :=
  OneLeImpAbsLeImp ∧ FactOneLeAbsLeMul ∧ FactLeAbsLeAddMax ∧ FactOneLe ∧ FactOneLeAbsLeSqrt ∧ FactLeAbsLe ∧
  FinsetImpOne ∧ GlobalSystemDegreeFnFinsetPrimes36 ∧ GlobalSystemDegreeFnFinsetPrimes40 ∧ GlobalSystemDegreeFnFinsetPrimesFinsetImp ∧ GlobalSystemDegreeFnFinsetPrimes42 ∧
  GlobalSystemDegreeFnFinsetPrimes43 ∧ GlobalSystemDegreeFnFinsetPrimesPrimesImp ∧ GlobalSystemDegreeFnFinsetPrimesNeZero ∧ GlobalSystemDegreeFnScaleStructFinsetMem ∧
  GlobalSystemDegreeFnFinsetPrimesPowDivImp

theorem oneLe15 : OneLeAndFactOne :=
  ⟨oneLe12, factOne, factLe2, factOne3, factOne2, factLe,
    finsetImp, globalSystem83, globalSystem9, globalSystem12, globalSystem19,
    globalSystem8, globalSystem79, globalSystem38, globalSystem102,
    globalSystem54⟩

end ExplicitBounds2
