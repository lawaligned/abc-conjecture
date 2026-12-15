import Arithmetic.AuxPoly.MemSupportWeight

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly

theorem fieldSet : FieldSetMvPolynomial := by
  intro σ K _ S F R hR hRS x2
  obtain ⟨G, rfl⟩ := x2
  have hF : F ≠ 0 := left_ne_zero_of_mul hR
  have hG : G ≠ 0 := right_ne_zero_of_mul hR
  rw [MvPolynomial.mem_supported] at hRS ⊢
  intro i hi
  apply hRS
  rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  rw [degreeOf_mul_eq hF hG]
  omega

end Arithmetic2.AuxPoly
