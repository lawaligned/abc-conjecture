import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage
import Arithmetic.CoreLib.RFiltration.LawOnEqJointMap

namespace ExplicitBounds2.NSAverageEqAverage
open CoreLib MetricCone

theorem average_eq_average6 {L : Type*} [ValLattice L] (u v : RFiltration L) : u.average2 ⊞₂ v.average2 = (u ⊞₂ v).average2 := by
  rw [RFiltration.average2, RFiltration.average2, RFiltration.average2, RFiltration.aux_eq_aux6, MetricCone.eq70, RFiltration.aux_eq_aux6,
    MetricCone.eq70, RFiltration.aux_eq_aux_add, RFiltration.average_eq_average_add_average, neg_add_rev]

end ExplicitBounds2.NSAverageEqAverage
