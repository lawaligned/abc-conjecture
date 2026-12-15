module

public import Arithmetic.CoreLib.ModP.EqGtEqCardMulSubAndZeroImports
public import Arithmetic.CoreLib.ModP.FrobLimitEqGtSmul

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

open Classical in
structure NeImpOpposite (L : OnePoint K → bool2 M) : Prop where
  opposite2 : ∀ s s', s ≠ s' → RFiltration.Opposite (L (ptEmb p s)) (L (ptEmb p s'))
  field124 : ∀ s, frobLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} L (ptEmb p s) = L (ptEmb p s)
def ZeroOneAnd (L : OnePoint K → bool2 M) (y : bool2 M) : Prop :=
  RFiltration.Pred64 (L (0 : K)) (L (1 : K)) y ∧ RFiltration.Pred64 (L (0 : K)) (L OnePoint.infty) y ∧
    RFiltration.Pred64 (L (1 : K)) (L OnePoint.infty) y
def PtEmbLawOnEq (L : OnePoint K → bool2 M) : Prop := ∀ s a, (L (ptEmb p s)).lawOn {a} = 0
end CoreLib.ModP
