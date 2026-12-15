module

public import Arithmetic.CoreLib.RFiltration.PushforwardSmulEqSmul

@[expose] public section

open scoped NNReal
noncomputable section
namespace CoreLib
open MetricCone

theorem MetricCone.zeroMem_and_mem_and {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] {J : Type*} {x x' : J → X}
    (opposite2 : ∀ j, x j ⊞₂ x' j = 0) (par : ∀ i j, Struct39 (x i) (x' i) (x j) ∧ Struct39 (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, ZeroMemSmulGeZero 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, Struct39 (x j) (x' j) y := by
  let P : X → Prop := fun z => ∀ j, Struct39 (x j) (x' j) z
  refine ⟨{y | ∃ y', y ⊞₂ y' = 0 ∧ P y ∧ P y' ∧ ∀ z, P z → Struct39 y y' z}, ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, zero_eq 0, fun j => struct_zero3 _ _, fun j => struct_zero3 _ _, fun z _ => by simp [Struct39]⟩
  · rintro a y ⟨y', h, hy, hy', hz⟩
    exact ⟨a • y', smul_zero2 h a, fun j => (hy j).smul a, fun j => (hy' j).smul a, fun z h => (hz z h).smul8 a⟩
  · rintro y ⟨y', h, hy, hy', hz⟩ w ⟨w', k, hw, hw', x2⟩
    obtain ⟨h₁, h₂⟩ := aux447 k h (x2 y hy) (x2 y' hy')
    exact ⟨y' ⊞₂ w', h₁, fun j => Struct39.box (opposite2 j) (hy j) (hw j), fun j => Struct39.box (opposite2 j) (hy' j) (hw' j),
      fun z h => h₂ z (x2 z h) (hz z h)⟩
  · rintro y ⟨-, -, hy, -⟩ w ⟨-, -, hw, -⟩ z ⟨z', h, -, -, hz⟩
    exact Struct39.inner__eq_inner__add_inner_2 h (hz y hy) (hz w hw)
  · exact ⟨x' j, opposite2 j, fun i => (par i j).1, fun i => (par i j).2, fun z h => h j⟩
  · exact ⟨x j, (eq70 _ _).trans (opposite2 j), fun i => (par i j).2, fun i => (par i j).1, fun z h => (h j).symm⟩
  · rintro j y ⟨-, -, hy, -⟩
    exact hy j

theorem RFiltration.Struct48.zeroMem_and_mem_and_mem_and_mem {L : Type*} [ValLattice L] {J : Type} {x x' : J → RFiltration L} (h : RFiltration.Struct48 x x') :
    ∃ 𝒦 : Set (RFiltration L), ZeroMemSmulGeZero 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, RFiltration.Pred64 (x j) (x' j) y := by
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := MetricCone.zeroMem_and_mem_and (x := x) (x' := x') h.opposite2 fun i j =>
    ⟨((h.opposite2 i).eq_pred_iff _).1 (h.pred5 i j).1, ((h.opposite2 i).eq_pred_iff _).1 (h.pred5 i j).2⟩
  exact ⟨𝒦, h₁, h₂, fun j y hy => ((h.opposite2 j).eq_pred_iff y).2 (h₃ j y hy)⟩

end CoreLib
