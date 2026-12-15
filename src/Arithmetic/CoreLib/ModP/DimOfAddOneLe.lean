module

public import Arithmetic.CoreLib.ModP.MapPtEmbDef
import Arithmetic.CoreLib.ModP.DimOfLeDimOfAdd

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem Plane2.integralIn_add_one_mul (P : Plane2 p M) (j : OnePoint (ZMod p)) : IntegralIn (P.H j) ((p + 1) * P.c.R) :=
  NSMemEqGt.integralIn_add_one_mul P j
theorem Plane2.integralIn_pow_add_mul (P : Plane2 p M) : IntegralIn P.fn151 ((p ^ 2 + 3 * p + 1) * P.c.R) :=
  ((NSMemEqGt.integralIn13 P).box (P.c.integralIn2.smul p)).mono (le_of_eq (by ring))
theorem Plane2.dimOf_add_one_le (P : Plane2 p M) (n : ℕ) : FinSystem.dimOf (P.E (n + 1)) ≤ FinSystem.dimOf (P.E n) +
    ∑ i ∈ Finset.range (n + 2), FinSystem.dimOf (P.fn151.step ((p ^ 2 + p + 1) * P.c.R - i)) :=
  (NSMemEqGt.dimOf_le_dimOf_add P (n + 1)).trans (add_le_add (NSMemEqGt.dimOf_add_one_add P) le_rfl)
theorem Plane2.aux33 (P : Plane2 p M) : ∀ᶠ n : ℕ in atTop, FinSystem.dimOf (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.totalOf - (n + 1) * mulTotalOfSub P.fn151 ((p ^ 2 + p + 1) * P.c.R) +
      nrmPowSub P.fn151 ((p ^ 2 + p + 1) * P.c.R) := by
  have sum : ∀ n, FinSystem.dimOf (P.E n) ≤ ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1),
      FinSystem.dimOf (P.fn151.step ((p ^ 2 + p + 1) * P.c.R - i)) := fun n => by
    induction n with
    | zero => simpa [NSMemEqGt.zero_one_eq_bot, FinSystem.dimOf_bot_sub_eq] using NSMemEqGt.dimOf_le_dimOf_add P 0
    | succ n ih => exact ((P.dimOf_add_one_le n).trans (add_le_add ih le_rfl)).trans_eq (Finset.sum_range_succ _ _).symm
  filter_upwards [eventually_ge_atTop (2 * ((p ^ 2 + 3 * p + 1) * P.c.R))] with n hn
  exact (sum n).trans (ProjLine.NSMemEqGt.sum_mem_range_add_one_sum_mem P.integralIn_pow_add_mul (s := 2 * p * P.c.R) (by push_cast; ring) hn)
end CoreLib.ModP
