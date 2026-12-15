module

public import Arithmetic.CoreLib.FinSystem.ClsEqEqEqMapSupEq
public import Arithmetic.CoreLib.FinSystem.FintypeSubImp

@[expose] public section

open Filter Topology
noncomputable section
namespace CoreLib.NSCompleteVarieties
universe u
open FinSystem
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FinSystem.{u} R} {N N' : FinSystem.{u} R}
  (U : Struct29 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem eqEq_eq_gt_app_le_eqEq_eq (U' : Struct29 𝒰 M' N') {φ : ∀ i, (M i).toLatticeSystem.Hom (M' i).toLatticeSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), FintypeSubDimOf (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.eqEq6 S ≤ U.eqEq6 T) :
    U'.eqEq6 (fun i => (φ i).app ι (S i)) ≤ U'.eqEq6 fun i => (φ i).app ι (T i) :=
  (U'.clsEqEqEqMap_sup'Eq ι).cls_le_cls_iff.2 <| ((U.clsEqEqEqMap_sup'Eq ι).cls_le_cls_iff.1 l).congr' <|
    h.mono fun i hi => (hi.rel_eq_sub_app (S i) (T i)).symm

theorem eqEq_eq_gt_app (U' : Struct29 𝒰 M' N') {φ : ∀ i, (M i).toLatticeSystem.Hom (M' i).toLatticeSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), FintypeSubDimOf (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.eqEq6 S = U.eqEq6 T) :
    U'.eqEq6 (fun i => (φ i).app ι (S i)) = U'.eqEq6 fun i => (φ i).app ι (T i) :=
  le_antisymm (eqEq_eq_gt_app_le_eqEq_eq U U' h e.le) (eqEq_eq_gt_app_le_eqEq_eq U U' h e.ge)

end CoreLib.NSCompleteVarieties
