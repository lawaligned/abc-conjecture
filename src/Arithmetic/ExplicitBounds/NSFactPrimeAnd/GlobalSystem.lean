import Arithmetic.ExplicitBounds.NSFactPrimeAnd.OneNamespaceDefPred
import Arithmetic.ExplicitBounds.NSFactPrimeAnd.GlobalSystemFintypeDecidableEq5
import Arithmetic.ExplicitBounds.NSFactPrimeAnd.FactPrimeNeZeroModPSystemStruct
import Arithmetic.ExplicitBounds.NSFactPrimeAnd.GlobalSystemFintypeDecidableEq3
import Arithmetic.ExplicitBounds.NSFactPrimeAnd.GlobalSystemFintypeDecidableEq2
import Arithmetic.ExplicitBounds.NSFactPrimeAnd.GlobalSystemFintypeDecidableEq4
import Arithmetic.ExplicitBounds.NSFactPrimeAnd.GlobalSystemFintypeDecidableEq

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSFactPrimeAnd

open CoreLib CoreLib.NSAbsFinEq MetricCone ExplicitBounds2.NSEqGtExists

def FactPrimeAndGlobalSystem : Prop :=
  FactPrimeNeZeroModPSystemStruct ∧ GlobalSystemFintypeDecidableEq7 ∧ GlobalSystemFintypeDecidableEqImpFin ∧ GlobalSystemFintypeDecidableEq5 ∧ GlobalSystemFintypeDecidableEq4 ∧
    GlobalSystemFintypeDecidableEq ∧ GlobalSystemFintypeDecidableEq6 ∧ GlobalSystemFintypeDecidableEq3 ∧ FinImpGe

theorem factPrime153 : FactPrimeAndGlobalSystem :=
  ⟨factPrime29, globalSystem96, globalSystem51, globalSystem55, globalSystem94,
    globalSystem86, globalSystem90, globalSystem10, finImp5⟩

def GlobalSystemTheoremEq : Prop :=
  GlobalSystemFintypeDecidableEq2

theorem globalSystem28 : GlobalSystemTheoremEq :=
  globalSystem42

end ExplicitBounds2.NSFactPrimeAnd
