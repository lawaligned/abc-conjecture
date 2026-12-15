module

public import Arithmetic.CoreLib.FinSystem.ClsEqEqEqMapSupEq
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem
variable {R : Type} [CommRing R] {I : Type} {M : I → LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def iInf2 (S : ∀ i, (M i).Sub ι) : Submodule R (ι → ∀ i, (M i).W) :=
  ⨅ i, (S i).1.comap (LinearMap.compLeft (LinearMap.proj i) ι)
omit [Fintype ι] in
theorem mem_iInf_one_iff_eq_gt {S : ∀ i, (M i).Sub ι} {x} : x ∈ iInf2 S ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf _
def iInfEqGt (S : ∀ i, (M i).Sub ι) : (LatticeSystem.piProd M).Sub ι := ⟨iInf2 S, S, fun _ => mem_iInf_one_iff_eq_gt⟩
omit [Fintype ι] in
theorem mem_iInf_one_iff2 {S : ∀ i, (M i).Sub ι} {x} : x ∈ (iInfEqGt S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := mem_iInf_one_iff_eq_gt
end LatticeSystem

namespace FinSystem.Struct29
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → FinSystem.{u} R} {N : FinSystem.{u} R}
  (U : Struct29 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

def eqEqEqMap_sup' (ι : Type) [Fintype ι] : BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) where
  toFun := U.eqEq6
  map_sup' := U.eq68
  map_inf' := U.eq65
  map_top' := U.top_eq_top
  map_bot' := U.eq_bot_eq_bot
theorem eqEq_eq_gt_iInf {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.eqEq6 (fun i => ⨅ j, S j i) = ⨅ j, U.eqEq6 (S j) := by
  have e : (fun i => ⨅ j, S j i) = Finset.univ.inf S := by
    rw [Finset.inf_univ_eq_iInf]
    exact funext fun i => (iInf_apply).symm
  rw [e, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (U.eqEqEqMap_sup' ι) _ S
theorem eqEq_eq_gt_iSup {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.eqEq6 (fun i => ⨆ j, S j i) = ⨆ j, U.eqEq6 (S j) := by
  have e : (fun i => ⨆ j, S j i) = Finset.univ.sup S := by
    rw [Finset.sup_univ_eq_iSup]
    exact funext fun i => (iSup_apply).symm
  rw [e, ← Finset.sup_univ_eq_iSup]
  exact map_finset_sup (U.eqEqEqMap_sup' ι) _ S
def clsEqEqEq {C : ℝ} (hC : ∀ i, (M i).totalOf ≤ C) : ValLattice.Struct29 𝒰 (fun i => (M i).Sub Unit) (N.Sub Unit) where
  cls := (U.eqEqEqMap_sup' Unit).toLatticeHom
  surj := U.surjective_eqEq
  clsEqGt2 := U.dimOfEqGt3
  bdd := ⟨C, .of_forall hC⟩
end FinSystem.Struct29

end CoreLib
