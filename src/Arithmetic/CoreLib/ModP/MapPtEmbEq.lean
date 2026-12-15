module

public import Arithmetic.CoreLib.ModP.UnitTheoremGSuccSuccEq
public import Arithmetic.CoreLib.ModP.DistGeZeroPow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}
open VecImpCovec
def absEqGt2 (v : Vec p) : OnePoint (ZMod p) → Vec p
  | OnePoint.infty => lmapDomainDefCovec succSucc_injectiveTheorem v
  | (s : ZMod p) => e p 0 + s • lmapDomainDefCovec succSucc_injectiveTheorem v
open Classical in
def mapPtEmbEq (z : OnePoint (ZMod p) → M.F) : CurveReduction p M :=
  zero7 p (Finset.univ.map (ptEmb p)) fun v => z (Function.invFun (ptEmb p) v)
def VecImpCovec.eqGtZeroModP (X : VecImpCovec a) (j : ℕ) (θ : ℝ) (ϱ : ℕ) (v : Vec p) : M.F :=
  (mapPtEmbEq fun s => X.F (absEqGt2 v s)).fn275 j (0 : K) (mulPowDefOppositePairSub p X.opposite2 j θ ϱ)

end CoreLib.ModP
