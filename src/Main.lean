import Statements.AbcInequalityRationalsProved
import Statements.MordellPlaneCurvesProved
import Statements.EffectiveRothProved
import Statements.EffectiveSubspaceProved
import Statements.ClassGroupsAndFieldsProved

/-!
# Main results

The headline theorems of this project. Each statement is spelled out in
`Statements/<Name>.lean`; `Statements/<Name>Proved.lean` checks that it agrees with the
definitions used internally and gives the proof.

* `MainResults.abc_inequality` : `AbcInequalityRationals.Statement`
* `MainResults.mordell_plane_curves` : `MordellPlaneCurves.Statement`
* `MainResults.effective_roth` : `EffectiveRoth.Statement`
* `MainResults.effective_subspace` : `EffectiveSubspace.Statement`
* `MainResults.class_groups_and_fields` : `ClassGroupsAndFields.Statement`
-/

namespace MainResults

/-- Explicit abc inequality over `ℕ`. For every `n` and all coprime positive `a`, `b` with `a + b = c`, `c ≤ K * rad (a * b * c) ^ (1 + 1 / (n + 1))` with `K = tower 3 (12 * n + 90)`, where `tower h x` is `x` under `h` iterated exponentials `2 ^ ·` and `rad` is the product of the prime factors. -/
theorem abc_inequality : AbcInequalityRationals.Statement :=
  AbcInequalityRationalsProved.statement_holds

/-- Height bound for points on plane curves. Let `G` be a polynomial in two variables over a number field `K` of total degree at most `δ`, irreducible over `ℚ̄`, whose function field has genus at least 2, with coefficients of height at most `η`. Every zero `(x, y)` of `G` in `K` has `max (h x) (h y) ≤ (15 δ d) ^ (2 * 10 ^ 9 * d) * (1 + η + log |disc K|) + (15 δ d) ^ (4 * 10 ^ 16 * d)`, where `d = [K : ℚ]`. -/
theorem mordell_plane_curves : MordellPlaneCurves.Statement :=
  MordellPlaneCurvesProved.statement_holds

/-- Effective Roth inequality. Let `α` be a real root of `f : ℤ[X]`, irreducible over `ℚ` of degree at least 2. For every `n`, integers `x` and `y > 0` with `rothExplicitThreshold (deg f) n * (1 + log (∑ |coeff f i|)) ≤ log y` satisfy `y ^ (-2 - 1 / (n + 1)) < |α - x / y|`. -/
theorem effective_roth : EffectiveRoth.Statement :=
  EffectiveRothProved.statement_holds

/-- Effective subspace theorem over a number field `K`. If a nonzero `x : Fin r → K` makes the product of the chosen linear forms over the given places at most `exp (-(r + 1 / (n + 1)) * [K : ℚ] * h x)` and `h x` exceeds `singleBound r R [K : ℚ] n` times a term in the height of the forms, the discriminant and the finite places, then `x` lies on a hyperplane `y ⬝ᵥ x = 0` with `y ≠ 0` and `h y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)`. -/
theorem effective_subspace : EffectiveSubspace.Statement :=
  EffectiveSubspaceProved.statement_holds

/-- Counting number fields and bounding class group torsion with explicit constants. `CountsFiveExponentials` uses constants of the form `tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)` to bound the number of degree `d` fields unramified outside `m`, of a given discriminant, of discriminant at most `X` (also with a lower bound on the indices), and the `l`-torsion of class groups in terms of `|disc K| ^ (1 / (g + 1))`; `countsSixExponentials` is the second counting statement of `Statements/ClassGroupsAndFields.lean`. -/
theorem class_groups_and_fields : ClassGroupsAndFields.Statement :=
  ClassGroupsAndFieldsProved.statement_holds

end MainResults
