module

public import Arithmetic.CoreLib.RFiltration.AuxStepEqLe
import Arithmetic.CoreLib.NSAbsSubAbs.SliceUnivEqOfReal

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace RFiltration
variable {L : Type*} [ValLattice L]
theorem and_eq2 (x y : RFiltration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) := NSAbsSubAbs.and_eq2 x y
def joint (x y : RFiltration L) : Measure (ℝ × ℝ) := (and_eq2 x y).choose
def lawOn (x : RFiltration L) : Measure ℝ := (joint x x).map Prod.fst
def average (x : RFiltration L) : ℝ := ∫ a, a ∂x.lawOn
def integralIoiZeroStepAdd (deg : L → ℝ) (x : RFiltration L) : ℝ :=
  (∫ a in Set.Ioi (0:ℝ), deg (x.step a)) + ∫ a in Set.Iic (0:ℝ), (deg (x.step a) - deg ⊤)
end RFiltration
def RFiltration.average2 {L : Type*} [ValLattice L] (y : RFiltration L) : RFiltration L := y.aux30 (-y.average)

end CoreLib
