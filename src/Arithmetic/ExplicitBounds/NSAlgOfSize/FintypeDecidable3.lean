import Arithmetic.ExplicitBounds.NSAlgOfSize.DetDivNotMem

section

noncomputable section
namespace ExplicitBounds2.NSAlgOfSize.LiftSubUnit
open MvPolynomial

theorem fintypeDecidable12 : FintypeDecidableEqCommRingFieldAlgebra := by
  intro ι R F _ _ _ _ _ T ρ x hx x2
  classical
  set M : Matrix {l // l ∉ T} {l // l ∉ T} F := fun i j => aeval x (pderiv (j : ι) (ρ i))
  have hM : M.det = 0 :=
    (AlgHom.map_det (aeval x) (Matrix.of fun i j : {l // l ∉ T} =>
        pderiv (j : ι) (ρ i))).symm.trans x2
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  set v : ι → F := fun l => if h : l ∈ T then 0 else w ⟨l, h⟩
  have fn94 : v = 0 := by
    refine hx.2 v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
    have h6 := congrFun hw ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at h6
    rw [← h6]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    simp [v, mul_comm]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  apply hw0
  funext j
  have hj := congrFun fn94 j
  simpa [v, j.2] using hj

end ExplicitBounds2.NSAlgOfSize.LiftSubUnit
