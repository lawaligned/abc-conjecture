import Arithmetic.ExplicitBounds.CountingFieldsBounds.UnramifiedOutsideWith2AddOneAnd

section

namespace ExplicitBounds2.CountingFieldsBounds2
open CountingFields2 ExplicitBounds2.CountingFieldsBounds2.NSZeroLtImp

def AllCountsWith2 (C : ℕ → ℕ) : Prop :=
    UnramifiedOutsideWith2 C ∧ DiscriminantMultiplicityWith2 C ∧ NearlyLinearWith2 C ∧
  MalleUpperWith2 C ∧ ClassGroupTorsionWith2 C

theorem mul_pow_pow {a b : ℕ} (h : a ≤ b) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : a * x ^ t ≤ b * x ^ t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.rpow_nonneg hx t)

end ExplicitBounds2.CountingFieldsBounds2

end
