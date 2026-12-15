import Arithmetic.ExplicitBounds.RothTheorem.CriterionBoundLiftBoundLePow

namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2

def rothExplicitThreshold2 (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

theorem rpow_lt_abs_sub_of_rothExplicitThreshold2 (n : ℕ) (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (hC : rothExplicitThreshold2 f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
      Real.log y) :
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y| :=
  leImp_eq_gt_pow _ n hf f rfl hirr α hα x y hy hC

end ExplicitBounds2.RothTheorem2
