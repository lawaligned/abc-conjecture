module

public import Arithmetic.CoreLib.VarPath.Disjoint
import Arithmetic.CoreLib.NSStruct.LimUnderAtTopEqGtTheorem

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

theorem FinSystemZeroMass.aux498 (m : FinSystemZeroMass BitIdx) : Nonempty (FinSystemZeroMass CoordIdx) :=
  ⟨⟨m.M, m.mass, NSStruct2.limUnderAtTopEq m, NSStruct2.dimOf_iSup_eq_gt_limUnder_move_step m, NSStruct2.finsetVar_posPath_limUnder m, NSStruct2.limUnder_add_eq_limUnder m, NSStruct2.finsetDisjoint_posPath_limUnder m,
    fun ℓ => NSStruct2.limUnderAtTopEqGtTheorem (m.Δ ℓ), NSStruct2.struct_posPath_finiteEq_limUnder m⟩⟩

end CoreLib
