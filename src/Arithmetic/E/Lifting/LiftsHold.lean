import Arithmetic.E.NSIsUniformP.MulPowMulToNNRealDef
import Arithmetic.E.NSIsUniformP.CombUnitEqGtEqGtEq
import Arithmetic.NSDef.FinsetMemPow
import Arithmetic.E.NSIsUniformP.MulSqrtBinEntropyMul
import Arithmetic.E.NSIsUniformP.LogRatioSubLogRatioLe
import Arithmetic.E.NSIsUniformP.OmegaImp
import Arithmetic.E.NSIsUniformP.FactPrime15
import Arithmetic.E.NSIsUniformP.FactPrime21
import Arithmetic.E.NSIsUniformP.FactPrime4
import Arithmetic.E.NSIsUniformP.FactPrime10
import Arithmetic.E.NSIsUniformP.FactPrime13
import Arithmetic.E.NSIsUniformP.FactPrime25
import Arithmetic.E.NSIsUniformP.DistPowLePow
import Arithmetic.E.NSIsUniformP.FactPrime19
import Arithmetic.E.NSIsUniformP.FactPrime23
import Arithmetic.E.NSIsUniformP.FactPrime26
import Arithmetic.E.NSIsUniformP.FactPrime11
import Arithmetic.E.NSIsUniformP.FactPrime2
import Arithmetic.E.NSIsUniformP.FactPrime22
import Arithmetic.E.NSIsUniformP.FactPrime12
import Arithmetic.E.NSIsUniformP.FactPrime17
import Arithmetic.E.NSIsUniformP.FactPrime5
import Arithmetic.E.NSIsUniformP.FactPrime24
import Arithmetic.E.NSIsUniformP.FactPrime6
import Arithmetic.E.NSIsUniformP.FactPrime14
import Arithmetic.E.NSIsUniformP.FactPrime16
import Arithmetic.E.NSIsUniformP.FactPrime20
import Arithmetic.E.NSIsUniformP.FactPrime18
import Arithmetic.E.NSIsUniformP.FactPrime7
import Arithmetic.E.NSIsUniformP.FactPrime9
import Arithmetic.E.NSIsUniformP.FactPrime8
import Arithmetic.E.NSIsUniformP.FactPrime3
import Arithmetic.E.NSIsUniformP.FactPrime
import Arithmetic.E.NSIsUniformP.FieldChar
import Arithmetic.E.NSIsUniformP.DefGlobal4
import Arithmetic.E.NSIsUniformP.DefGlobal2
import Arithmetic.E.NSIsUniformP.DefGlobal
import Arithmetic.E.NSIsUniformP.DefGlobal6
import Arithmetic.E.NSIsUniformP.DefGlobal3
import Arithmetic.E.NSIsUniformP.DefGlobal7
import Arithmetic.E.NSIsUniformP.DefGlobal5
import Arithmetic.E.Lifting.FactPrime4
import Arithmetic.E.Lifting.FactPrime3
import Arithmetic.E.Lifting.FactPrime2
import Arithmetic.E.Lifting.FactPrime5
import Arithmetic.E.Lifting.NrmEqMulSqrtAnd
import Arithmetic.E.Lifting.FactPrime6
import Arithmetic.E.Lifting.FactPrime7
import Arithmetic.E.Lifting.FactPrime
import Arithmetic.E.Lifting.MulDivLeLogRatio
import Arithmetic.E.Lifting.Lemmas2
import Arithmetic.E.Lifting.DefGlobal4
import Arithmetic.E.Lifting.DefGlobal3
import Arithmetic.E.Lifting.Lemmas
import Arithmetic.E.Lifting.Lemmas4
import Arithmetic.E.Lifting.DefGlobal
import Arithmetic.E.Lifting.Lemmas3
import Arithmetic.E.Lifting.DefGlobal5
import Arithmetic.E.Lifting.DefGlobal2

namespace Arithmetic2.E.Lifting

open Arithmetic2.E.NSIsUniformP

theorem lifts_hold : Lifts := by
  have f3 : FactPrimeNeZero15 := factPrime112
  have o1 : OmegaImpOmega := omegaImp2
  have d4 : DefPredImpPrimeWindowLeSum := defPred
  have d5 : DefPredImp := defPred2
  have f4 : FactPrimeNeZero20 := factPrime131 factPrime116
  have f5 : FactPrimeNeZero10 := factPrime18 (factPrime71 f3 factPrime6 factPrime7) factPrime92
  have d6 : DefGlobalSystemDegreeFn3 := defGlobal fieldChar9 d4 d5 f5
  have d7 : DefGlobalSystemDegreeFn5 := defGlobal9 d4 d5 factPrime19 d6
  have d8 : DefGlobalSystemDegreeFnPredNeZero := defGlobal10 d4 d5 o1 (factPrime138 o1)
  have d9 : DefGlobalSystemDegreeFnPredImpGe := defGlobal3 d4 d5 d7 (factPrime93 f3) factPrime117 d8
    factPrime109 factPrime62 factPrime33
  have f6 : FactPrimeNeZero26 :=
    factPrime42 factPrime20 f4 (factPrime102 factPrime116 f4) factPrime98
  have d10 : DefGlobalSystemDegreeFn9 := defGlobal8 d4 d5 (defGlobal5 d4 d5 o1 factPrime75) d8
    factPrime38 factPrime27 factPrime45 f6 factPrime26 (factPrime132 o1) factPrime117 factPrime62 factPrime91
  have d11 : DefGlobalSystemDegreeFn6 := defGlobal12 d4 d5 aux126
  exact @lifts2 d4 d9 d10 d11 factPrime64 factPrime129 factPrime37 fn107 factPrime55 pred25 defPred6
    defGlobal11 defGlobal6 factPrime53 factPrime146 factPrime140 defPred3 defPred5 defGlobal2 defPred4
    defGlobal4 defGlobal7

end Arithmetic2.E.Lifting
