module

public import Arithmetic.CoreLib.Fintype
import Arithmetic.CoreLib.InclOfFintypeSub.NonemptyFintypeEqMassInclOfZMod
import Arithmetic.CoreLib.FinSystem.DimOfUnit

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

theorem Full.Local2.nonempty_fintype_eqMass_inclOf {Z : Full} (P : Nat.Primes) (D : Z.Local2 P) :
    Nonempty (Fintype2 Z.eqMassEq D.inclOf2 (AlgebraicClosureZModOne P)) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  D.nonempty_fintype_eqMass_inclOf_zMod.elim fun r => r.aux290 (K' := AlgebraicClosure (ZMod P.1))

end CoreLib
