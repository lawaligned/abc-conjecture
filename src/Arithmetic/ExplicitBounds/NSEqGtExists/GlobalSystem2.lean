import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes4
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem3
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes6
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes2
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes3
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystemDegreeFnFinsetPrimes5

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSEqGtExists

open CoreLib CoreLib.NSAbsFinEq MetricCone

def GlobalSystemAndGlobalSystem2 : Prop :=
  GlobalSystemDegreeFnFinsetPrimes31 ∧ GlobalSystemDegreeFnFinsetPrimes12 ∧ GlobalSystemDegreeFnFinsetPrimes6 ∧ GlobalSystemDegreeFnFinsetPrimesImp ∧ GlobalSystemDegreeFnFinsetPrimes19 ∧
      GlobalSystemDegreeFnFinsetPrimesFintype ∧ GlobalSystemDegreeFnFinsetPrimes3 ∧ GlobalSystemDegreeFnFinsetPrimes4 ∧ GlobalSystemDegreeFnFinsetPrimes ∧
      GlobalSystemDegreeFnFinsetPrimes23 ∧
  GlobalSystemDegreeFnFinsetPrimes35 ∧ GlobalSystemDegreeFnFinsetPrimes25 ∧ GlobalSystemDegreeFnFinsetPrimes24 ∧ GlobalSystemDegreeFnFinsetPrimes39 ∧ GlobalSystemDegreeFnFinsetPrimes26 ∧ GlobalSystemDegreeFnFinsetPrimes13 ∧
      GlobalSystemDegreeFnFinsetPrimes34 ∧ GlobalSystemDegreeFnFinsetPrimes18 ∧ GlobalSystemDegreeFnFinsetPrimes30 ∧ GlobalSystemDegreeFnFinsetPrimes27 ∧
  GlobalSystemDegreeFnFinsetPrimes17 ∧ GlobalSystemDegreeFnFinsetPrimes5 ∧ GlobalSystemDegreeFnFinsetPrimes2 ∧ GlobalSystemDegreeFnFinsetPrimes7 ∧
      GlobalSystemDegreeFnFinsetPrimes21 ∧ GlobalSystemDegreeFnFinsetPrimes20 ∧ GlobalSystemDegreeFnFinsetPrimes8 ∧ GlobalSystemDegreeFnFinsetPrimes16 ∧
      GlobalSystemDegreeFnFinsetPrimes11 ∧ GlobalSystemDegreeFnFinsetPrimes9 ∧ GlobalSystemDegreeFnFinsetPrimes22 ∧ GlobalSystemDegreeFnRenamingGroup ∧ GlobalSystemDegreeFnRangeStep

theorem globalSystem107 : GlobalSystemAndGlobalSystem2 :=
  ⟨globalSystem39, globalSystem70, globalSystem68, globalSystem89, globalSystem18,
    globalSystem63, globalSystem80, globalSystem78, globalSystem75,
    globalSystem53, globalSystem27, globalSystem93, globalSystem62, globalSystem36, globalSystem43,
    globalSystem37, globalSystem33, globalSystem22, globalSystem44, globalSystem64,
    globalSystem67, globalSystem24, globalSystem69, globalSystem25,
    globalSystem32, globalSystem84, globalSystem26, globalSystem52,
    globalSystem71, globalSystem13, globalSystem16, globalSystem100, globalSystem47⟩

def GlobalSystemAndGlobalSystem : Prop :=
  GlobalSystemDegreeFnFinsetPrimes33 ∧ GlobalSystemDegreeFnFinsetPrimes14

theorem globalSystem50 : GlobalSystemAndGlobalSystem :=
  ⟨globalSystem101, globalSystem61⟩

end ExplicitBounds2.NSEqGtExists
