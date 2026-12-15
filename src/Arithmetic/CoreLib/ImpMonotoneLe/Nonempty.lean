module

public import Arithmetic.CoreLib.ImpMonotoneLe.NonemptySubUnit
public import Arithmetic.CoreLib.Closed.NonemptyTow

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

namespace ImpMonotoneLe
variable {T : Type} [Preorder T] (τ : ImpMonotoneLe T)

theorem nonempty5 : Nonempty τ.Real :=
  let ⟨P⟩ := τ.nonempty_subUnit
  let ⟨_, ⟨e⟩⟩ := P.N.nonempty_tow738040 P.struct2
  P.nonempty5 e

end ImpMonotoneLe

end CoreLib
