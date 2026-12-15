import Arithmetic.AuxPoly.WdegOneLe
import Arithmetic.CoreLib.JetTheory.DepMemVanishAtIntPt

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

theorem imp11 : Imp11 := by
  intro x2 d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn x3 hθ hN hQ hω z
  refine dep_eq_zero.2 fun I hI => ?_
  have h6 : D p K I Q ∈ wtLE p dep K 1 N := mem_wtLE_dep_iff.2 fun a ha =>
    (mem_wtLE_dep_iff.1 (mem_wtLE_dep_sub I hQ) a ha).trans (sub_le_self _ (zero_le36 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ fn259 d n M) →
      D p K I Q ∈ vanishAt dep K (intPt p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => mem_wtGT_dep_iff.2 fun a ha => by
    have h1 := mem_wtGT_dep_iff.1 (mem_vanishAt_dep_sub I (hω ω h)) a ha
    have h2 : wdeg p (indWt T) a ≤ wdeg p 1 a := wdeg_le_wdeg2 (fun l => by unfold indWt; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (FactPrimeLtImp.fn165 p n K dep Ξ) (D p K I Q) ∈ wtLE p (constDep d n) K 1 (M * θ) :=
    mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 (FactPrimeLtImp.dep_mem_wtLE_one_mul hn x3 h6) a ha).trans hN
  have h0 := x2 d n M p hp K θ _ hθ hsub fun ω h => FactPrimeLtImp.dep_mem_vanishAt_intPt hn ω (hind ω h)
  rw [← FactPrimeLtImp.intPt_dep_eq_dep hn z, h0, map_zero]

end Arithmetic2.AuxPoly
