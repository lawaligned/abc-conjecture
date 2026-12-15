module

public import Arithmetic.CoreLib.LatticeSystem.MapLeMap
import Arithmetic.CoreLib.NSAux.EqCarrierEqEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem
variable {R : Type} [CommRing R]
theorem fintype_surjective_app_and_fintype_sub_app (M : LatticeSystem.{u} R) (c : M.Struct) : ∃ (N : LatticeSystem.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B := NSAux12.fintype_surjective_app_and_fintype_sub_app M c
end LatticeSystem

end CoreLib
