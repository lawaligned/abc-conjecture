module

public import Arithmetic.CoreLib.MeasureFinIsFiniteMeasure.MeasureFinIsFiniteMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSAbsOneMem
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [ValLattice L]

theorem memLp6 (C : MeasureFinIsFiniteMeasure Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : RFiltration L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have law : x.lawOn = C.ν.map g := RFiltration.lawOn_eq x fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, ← h]
    exact (C.measurableSetImpCell _ (hg measurableSet_Ici)).symm
  exact (law ▸ RFiltration.memLp_lawOn x : MemLp (fun a : ℝ => a) 2 (C.ν.map g)).comp_of_map hg.aemeasurable

theorem eq_and_eq_and (C : MeasureFinIsFiniteMeasure Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : RFiltration L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.fn162 f = x ∧ C.fn162 (-f) = x' := by
  have mem := memLp6 C hg fun a => (h a).1
  refine ⟨mem.toLp g, mem.coeFn_toLp, RFiltration.ext (funext fun a => ?_), RFiltration.ext (funext fun a => ?_)⟩
  · exact (C.step_eq_cell_abs _ hg mem.coeFn_toLp a).trans (h a).1
  · exact (C.step_eq_cell_abs _ hg.neg ((Lp.coeFn_neg _).trans mem.coeFn_toLp.neg) a).trans (h a).2

end CoreLib.NSAbsOneMem
