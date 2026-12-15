module

public import Arithmetic.CoreLib.ModP.MapPtEmbDef
import Arithmetic.CoreLib.ModP.OptionOnePointZMod

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem Plane2.one19 (P : Plane2 p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.totalOf - (n + 1) * (mulTotalOfSub P.c.z P.c.R + ∑ j, ∑ a, mulTotalOfSub (P.z j a) P.c.R) -
      p * (nrmPowSub P.c.z P.c.R + ∑ j, ∑ a, nrmPowSub (P.z j a) P.c.R) +
      (∑ j, nrmPowSub (P.mapPtInvFunInfty j) ((p + 1) * P.c.R) + ∑ a, ∑ b, nrmPowSub (P.mapPtInvFunInftyDefOnePoint a b) ((p + 1) * P.c.R)) ≤
    FinSystem.dimOf (P.E n) := by
  let z : NSDef2.OptionOnePointZMod p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, IntegralIn (z l) P.c.R := fun l => by
    cases l with
    | none => exact P.c.int
    | some x => exact P.int x.1 x.2
  have star : ∀ j, (invFunPtEmbVariable p fun t => z (NSDef2.absEqGt2 (.inl j) t)) = invFunEqGt P.c.z P.z j := fun j =>
    congrArg (invFunPtEmbVariable p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  have off : ∀ a b, (invFunPtEmbVariable p fun t => z (NSDef2.absEqGt2 (.inr (a, b)) t)) = invFunEqGtElimInfty P.z a b := fun a b =>
    congrArg (invFunPtEmbVariable p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  filter_upwards [NSDef2.one19 hz] with n hn
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, iInf_option, iInf_prod, star, off] at hn
  exact hn
end CoreLib.ModP
