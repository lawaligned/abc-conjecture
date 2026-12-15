module

public import Arithmetic.CoreLib.ModP.Eqv2
import Arithmetic.CoreLib.ModP.GLfinEqGtUnit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open VecImpCovec
theorem Zero2.pred_and_zeroAnd_of_exists_struct (O : Struct25 K (GLfin p)) (Q : Zero2 O.a) (hQ : Q.Pred62) :
    ∃ (O' : Struct25 K (GLfin p)) (d : FintypeSubApp O.a O'.a) (P : VecImpCovec O'.a), (∀ v ≠ 0, P.F v = d.unit2 (Q.F v)) ∧
      ∀ G : VecImpCovec O.a, Q.Def4 G → ∃ G' : VecImpCovec O'.a, d.Pred10 G G' ∧ ZeroAndZero G' P :=
  Top.pred_and_zeroAnd_of_exists_struct O Q hQ

end CoreLib.ModP
