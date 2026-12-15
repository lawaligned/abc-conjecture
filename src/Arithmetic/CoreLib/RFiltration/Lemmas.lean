module

public import Arithmetic.CoreLib.MeasureFinIsFiniteMeasure.MeasureFinIsFiniteMeasure
import Arithmetic.CoreLib.NSAbsOneMem.MemLp
import Arithmetic.CoreLib.NSStruct.ERealMeasurableAndCell

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace RFiltration
variable {L : Type*} [ValLattice L]
open MetricCone
theorem Struct48.aux489 {J : Type} [Countable J] {x x' : J → RFiltration L} (h : Struct48 x x') :
    ∃ C : MeasureFinIsFiniteMeasure (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, Pred37 (x j) (x' j) S) → C.Pred37 S := NSStruct8.aux489 h
theorem Struct48.zero_zero {J : Type} [Fintype J] {x x' : J → RFiltration L} (h : Struct48 x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (fn162 : Lp ℝ 2 ν → RFiltration L), Isometry fn162 ∧
      (∀ f g, fn162 (f + g) = fn162 f ⊞₂ fn162 g) ∧ (∀ (c : ℝ≥0) f, fn162 ((c : ℝ) • f) = c • fn162 f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ fn162 f = x j ∧ fn162 (-f) = x' j) ∧
      (∀ f, (fn162 f).lawOn = ν.map f) ∧
      ∀ S, (∀ j, Pred37 (x j) (x' j) S) → ∀ f, Pred37 (fn162 f) (fn162 (-f)) S := by
  obtain ⟨C, coord, pred5⟩ := h.aux489
  exact ⟨C.ν, C.fin, C.fn162, C.isometry2, C.add_eq18, C.smul_eq_smul34,
    fun j => NSAbsOneMem.eq_and_eq_and C (measurable_pi_apply j) (coord j), C.lawOn_eq_map,
    fun S hS => (C.pred_iff2 S).1 (pred5 S hS)⟩
theorem aux463 {J : Type} {x x' : J → RFiltration L} (C : MeasureFinIsFiniteMeasure (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.fn162 f = x j ∧ C.fn162 (-f) = x' j :=
  NSAbsOneMem.eq_and_eq_and C (measurable_pi_apply j) (h j)
end RFiltration

end CoreLib
