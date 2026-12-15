module

public import Arithmetic.CoreLib.ModP.FintypeSubApp
public import Arithmetic.CoreLib.ModP.CurveReduction
public import Arithmetic.CoreLib.ProjLine.LawOnEqLawOn

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime]
theorem ge_zero_pow_inv (j : ℕ) : ((p : ℝ≥0) ^ j)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
def mulPowDefOppositePairSub {n n' : M.F} (h : RFiltration.Opposite n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) : ProjLine.OppositePair M :=
  (aux489 h (ge_zero_pow_inv p j) θ (ϱ * p ^ j)).choose
def fn256 (e : ProjLine.OppositePair M) (m : ℤ) : M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
structure AndStepEq (e c : ProjLine.OppositePair M) (cs : ℤ → ProjLine.OppositePair M) : Prop where
  pred5 : RFiltration.Pred64 e.z e.z' c.z ∧ RFiltration.Pred64 e.z e.z' c.z'
  eq : ∀ m t, c.z.step t ⊓ fn256 e m = (cs m).z.step t ⊓ fn256 e m ∧
    c.z'.step t ⊓ fn256 e m = (cs m).z'.step t ⊓ fn256 e m
structure OppositeAndModP (α α' β β' : M.F) : Prop where
  field78 : RFiltration.Opposite α α'
  opposite : RFiltration.Opposite β β'
  pred5 : RFiltration.Pred64 α α' β ∧ RFiltration.Pred64 α α' β'

end CoreLib.ModP
