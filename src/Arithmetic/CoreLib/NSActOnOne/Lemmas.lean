module

public import Arithmetic.CoreLib.NSActOnOne.DimOfEqSumDimOfSubDimOfEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace NSActOnOne2
open LatticeSystem LatticeSystem.Sub FinSystem
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section ImpImp2
variable {M : LatticeSystem.{u} R} {A B : M.Sub κ} {hBA : B ≤ A}

omit [Fintype ι] in
theorem eq_gt_mem_one {S : (LatticeSystem.fn148 A B hBA).Sub ι} (x : ι → A.1) :
    (fun i => Submodule.Quotient.mk (x i)) ∈ S.1 ↔ (fun p : ι × κ => (x p.1).1 p.2) ∈ (carrierEqOneDef S).1 :=
  ⟨fun h => ⟨fun i => (x i).2, h⟩, fun ⟨_, h⟩ => h⟩

omit [Fintype ι] in
theorem eq103 (y : ι → (LatticeSystem.fn148 A B hBA).W) : ∃ x : ι → A.1, y = fun i => Submodule.Quotient.mk (x i) := by
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
  exact ⟨x, funext fun i => (hx i).symm⟩

end ImpImp2

variable {M : FinSystem.{u} R} (C : M.FinAddOne) {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hf : ∀ j, (C.c j).mapEnd f ≤ C.c j)
include hf

end NSActOnOne2

end CoreLib
