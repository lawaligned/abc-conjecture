module

public import Arithmetic.CoreLib.ModP.PredAndNonemptyMeasureFin
public import Arithmetic.CoreLib.ModP.NonemptySetGe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
theorem aux204 [IsAlgClosed K] (hM : M.totalOf = 1) (X : VecImpCovec a) : Nonempty (MeasureFinIsFiniteMeasureSuppIco X) := by
  obtain ⟨O', d, X', h, ⟨B⟩⟩ := pred_and_nonempty_measureFin ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := Struct47.nonempty_setGe2 ⟨⟨⟨M, a, hM⟩, O', d⟩, X, X', h, B⟩
  obtain ⟨B'⟩ := P.aux39 T.src.one
  exact B'.aux70 hM E.i X

end CoreLib.ModP
