module

public import Arithmetic.CoreLib.GlobalSystem.GlobalSystem
public import Arithmetic.CoreLib.ProjLine.Lemmas4Imports
import Arithmetic.CoreLib.Basic

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

theorem GlobalSystem.mass_eq_mass (A : GlobalSystem) {k} (E E' E'' : ProjLine.Data2 A.M k) (I I' : Finset CoordIdx) (hI : Disjoint I I')
    (h : ∀ v a, LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).eq20 p = (E.h A.mass).eq20 p ⊞₂ (E'.h A.mass).eq20 p :=
  ProjLine.add (fun S T hS hT => A.prod I I' hI S T hS hT) E E' E'' h h' hg hz p hp

end CoreLib
