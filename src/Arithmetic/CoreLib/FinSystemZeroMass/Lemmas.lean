module

public import Arithmetic.CoreLib.FinSystemZeroMass.FintypeDecidableAndStructUnitIsTame
import Arithmetic.CoreLib.FinSystemZeroMass.DimOfEqDimOfMul

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

namespace FinSystemZeroMass
variable {m : FinSystemZeroMass CoordIdx} {J : ImpImpImpStructure CoordIdx} {Δ : ℕ → ImpImpImpStructure CoordIdx} (tendstoAtTop : m.FintypeDecidableEqFintype20 J) (h : StructUnitFintype VarPath.IsTame J Δ)
  {M : FinSystem.{0} ℚ} {F : VarPath CoordIdx → M.F} (r : Struct41 VarPath.IsTame J M F)
include tendstoAtTop h r
theorem FintypeDecidableEqFintype20.aux5 : FinsetDisjointImp VarPath.IsTame F := tendstoAtTop.finsetDisjoint h r
end FinSystemZeroMass

end CoreLib
