module

public import Arithmetic.CoreLib.FinSystemZeroMass.Lemmas

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

theorem FinSystemZeroMass.nonempty_coordIdx (m : FinSystemZeroMass CoordIdx) : Nonempty CoordIdxImpCoordIdx :=
  let ⟨J, Δ, tendstoAtTop, h⟩ := m.fintypeDecidable_and_structUnit_isTame
  let ⟨M, F, r, gen⟩ := h.eq103 plusImp_isTame_varPath_imp
  ⟨⟨J, Δ, M, F, h, r, gen, tendstoAtTop.aux5 h r, tendstoAtTop.add h r, tendstoAtTop.lift h r, tendstoAtTop.aux67 h r⟩⟩

end CoreLib
