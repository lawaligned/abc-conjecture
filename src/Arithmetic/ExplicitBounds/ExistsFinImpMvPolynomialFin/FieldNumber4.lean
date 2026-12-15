import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.EqGtDefClassicalValuationField

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open Polynomial

namespace FieldNumberFieldFinImpSmul

theorem sum_smul_add_mul {d : ℕ} (c : ℚ) (u u' : Fin d → ℚ) :
    (∑ i, C ((c • u + u') i) * X ^ (i : ℕ)) =
      c • (∑ i, C (u i) * X ^ (i : ℕ)) + ∑ i, C (u' i) * X ^ (i : ℕ) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_add, C_mul, add_mul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_eq_C_mul, mul_assoc]

end FieldNumberFieldFinImpSmul

theorem fieldNumber63 : FieldNumberFieldFinImpSmul := by
  intro F _ _ d x₀ c u u'
  simp only [NS393.NSAddLePow.fn75]
  rw [FieldNumberFieldFinImpSmul.sum_smul_add_mul, map_add, map_smul, map_add, map_smul, Algebra.smul_def, eq_ratCast]
  ring

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
