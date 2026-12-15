import Arithmetic.AuxPoly.MemSupportWeight

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly

theorem fieldFintype2 : FieldFintypePolynomial := by
  intro L σ _ _ v fn94
  have h := fn94.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h

end Arithmetic2.AuxPoly
