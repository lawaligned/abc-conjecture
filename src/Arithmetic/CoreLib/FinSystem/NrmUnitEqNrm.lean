module

public import Arithmetic.CoreLib.FinSystem.FintypeSubImp
import Arithmetic.CoreLib.NSActOnOne.OfDataEqPushforwardEqUnit
import Arithmetic.CoreLib.NSActOnOne.FieldEqGtTheoremSub
import Arithmetic.CoreLib.NSActOnOne.DimOfEqSumDimOfSubDimOfEq
import Arithmetic.CoreLib.NSActOnOne.Lemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace FinSystem
variable {R : Type} [CommRing R] {M N : FinSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open MetricCone
namespace FintypeSubImp
variable (d : FintypeSubImp M N)
@[simp] theorem step_eq_step13 (x : M.F) (a : ℝ) : (d.unit2 x).step a = d.eq53 Unit (x.step a) := rfl
include d in
theorem totalOf : N.totalOf = M.totalOf := by rw [FinSystem.totalOf, ← d.top_eq, d.dimOfEqDimOf, FinSystem.totalOf]
theorem bot_eq_bot : d.eq53 ι ⊥ = ⊥ := RFiltration.bot_eq_bot4 _ (d.dimOfEqDimOf ι)
theorem map_eq_map13 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : d.eq53 κ (A.map t) = (d.eq53 ι A).map t := NSActOnOne2.map_eq_map13 d h' A
theorem piProd_eq_piProd_eq_gt {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.eq53 (ι × J) (LatticeSystem.Sub.piProd A) = LatticeSystem.Sub.piProd fun j => d.eq53 ι (A j) := NSActOnOne2.piProd_eq_piProd_eq_gt d A
theorem lipschitzWith_one_unit : LipschitzWith 1 d.unit2 := RFiltration.lipschitzWith_one_pushforward _ (d.dimOfEqDimOf Unit) (d.top_eq Unit)
theorem inner__inner__le (x y : M.F) : inner_ x y ≤ inner_ (d.unit2 x) (d.unit2 y) := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ x y).1
theorem nrm_unit_eq_nrm4 (x : M.F) : nrm (d.unit2 x) = nrm x := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ x x).2
theorem unit_lawOn_eq_lawOn2 (x : M.F) : (d.unit2 x).lawOn = x.lawOn := RFiltration.pushforward_lawOn_eq_lawOn _ _ _ x
theorem unit_average_eq_average (x : M.F) : (d.unit2 x).average = x.average := RFiltration.pushforward_average_eq_average _ _ _ x
theorem unit_smul_eq_smul_unit (t : ℝ≥0) (x : M.F) : d.unit2 (t • x) = t • d.unit2 x := RFiltration.pushforward_smul_eq_smul _ _ _ t x
theorem unit_zero_eq_zero : d.unit2 0 = 0 := RFiltration.pushforward_zero_eq_zero _ _ _
theorem unit_eq_unit8 {x y : M.F} (h : inner_ (d.unit2 x) (d.unit2 y) = inner_ x y) : d.unit2 (x ⊞₂ y) = d.unit2 x ⊞₂ d.unit2 y :=
  RFiltration.pushforward_eq_pushforward _ _ _ x y h
theorem opposite_unit2 {x x' : M.F} (h : RFiltration.Opposite x x') (e : dist (d.unit2 x) (d.unit2 x') = dist x x') :
    RFiltration.Opposite (d.unit2 x) (d.unit2 x') := h.pushforward _ _ _ e
end FintypeSubImp

namespace FinAddOne
variable (C : M.FinAddOne)
theorem aux504 (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ
theorem dimOf_defFin_eq_dimOf (S T : M.Sub ι) : dimOf (C.defFinAddEq ι S ⊓ C.defFinAddEq ι T) =
    ∑ j, dimOf (eqPullbackSelMat (C.aux504 j) ι S ⊓ eqPullbackSelMat (C.aux504 j) ι T) := NSActOnOne2.dimOf_defFin_eq_dimOf C S T
theorem fintypeSub_and_fintype_sub_app_iInf_eq : ∃ φ : (FinSystem.piProd fun j => M.theoremFintypeImp _ _ (C.aux504 j)).toLatticeSystem.Hom C.eq53.toLatticeSystem, FintypeSubDimOf φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (LatticeSystem.iInfOneComap fun j => eqPullbackSelMat (C.aux504 j) ι S) = C.defFinAddEq ι S :=
  NSActOnOne2.fintypeSub_and_fintype_sub_app_iInf_eq C
theorem app_eq7 {G : Type} [Group G] (a : SysAction G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : SysAction G C.eq53, C.eq54.FintypeSubAppEqApp a b ∧
      ∀ g ι [Fintype ι] S, LatticeSystemStrictFintypeSubRel.lift ((b.hom g).app ι S) = (a.hom g).app _ (LatticeSystemStrictFintypeSubRel.lift S) :=
  NSActOnOne2.app_eq7 C a h
theorem opposite6 {n n' : M.F} (h : RFiltration.Opposite n n') (hc : ∀ j, RFiltration.Pred37 n n' (C.c j)) :
    RFiltration.Opposite (C.fn239 n) (C.fn239 n') := NSActOnOne2.opposite6 C h hc
end FinAddOne

section Sec14
variable {b a : M.Sub Unit} (h : b ≤ a)
@[simp] theorem ofData_step_eq_eqPullback (x : M.F) (c : ℝ) : (ofDataUnitOne h x).step c = eqPullbackSelMat h Unit (x.step c) := rfl
theorem surjective_eqPullback : Function.Surjective (eqPullbackSelMat h ι) := fun T => ⟨_, NSActOnOne.eqPullback_eq2 T⟩
theorem eqPullback_le_eqPullback_iff {S T : M.Sub ι} :
    eqPullbackSelMat h ι S ≤ eqPullbackSelMat h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← NSActOnOne.le_iff_le5, NSActOnOne.eqPullback_eq_pow, NSActOnOne.eqPullback_eq_pow, sup_le_iff, and_iff_left le_sup_right]
theorem eqPullback_eq_eqPullback3 {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    eqPullbackSelMat h ι (S ⊓ T) = eqPullbackSelMat h ι S ⊓ eqPullbackSelMat h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (LatticeSystem.Sub.pow_le_pow6 h)
  refine NSActOnOne.injective13 ?_
  rw [NSActOnOne.eq476, NSActOnOne.eqPullback_eq_pow, NSActOnOne.eqPullback_eq_pow, NSActOnOne.eqPullback_eq_pow, sup_eq_left.2 hb, sup_comm (S ⊓ _),
    sup_inf_assoc_of_le _ hb, ← inf_inf_distrib_right, sup_comm]
theorem eqPullback_eq_eqPullback2 {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    eqPullbackSelMat h ι (S ⊔ T) = eqPullbackSelMat h ι S ⊔ eqPullbackSelMat h ι T := by
  refine NSActOnOne.injective13 ?_
  rw [NSActOnOne.eq435, NSActOnOne.eqPullback_eq_pow, NSActOnOne.eqPullback_eq_pow, NSActOnOne.eqPullback_eq_pow, ← sup_sup_distrib_right,
    inf_eq_left.2 hT, sup_comm S, sup_inf_assoc_of_le _ hT, sup_comm T]
theorem eqPullback_map_le_eqPullback (t : Matrix κ ι R) (S : M.Sub ι) : (eqPullbackSelMat h ι S).map t ≤ eqPullbackSelMat h κ (S.map t) := by
  rw [← NSActOnOne.le_iff_le5, NSActOnOne.map_eq_map11, NSActOnOne.eqPullback_eq_pow, NSActOnOne.eqPullback_eq_pow]
  exact sup_le (NSActOnOne.pow_map_le_map t S a b) le_sup_right
theorem eqPullback_map_eq_eqPullback (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    eqPullbackSelMat h κ (S.map t) = (eqPullbackSelMat h ι S).map t := by
  refine le_antisymm ?_ (eqPullback_map_le_eqPullback h t S)
  rw [← NSActOnOne.le_iff_le5, NSActOnOne.map_eq_map11, NSActOnOne.eqPullback_eq_pow, NSActOnOne.eqPullback_eq_pow, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (LatticeSystem.Sub.map_le_map2 t le_sup_left)) _
theorem fact_le (x y : M.F) : haveI : Fact (b ≤ a) := ⟨h⟩
    RFiltration.joint (ofDataUnitOne h x) (ofDataUnitOne h y) = RFiltration.joint (RFiltration.eq52 b a x) (RFiltration.eq52 b a y) := by
  have : Fact (b ≤ a) := ⟨h⟩
  rw [NSActOnOne.ofData_eq_pushforward_eqUnit, NSActOnOne.ofData_eq_pushforward_eqUnit]
  exact RFiltration.joint_pushforward_eq_joint2 _ _ _ (NSActOnOne.eqUnitOne h).map_inf _ _
theorem lipschitzWith_one_ofData : LipschitzWith 1 (ofDataUnitOne h) :=
  .mk_one fun x y => (RFiltration.dist_ofData_le_sqrt_mul_dist (eqPullbackSelMat h Unit) 1 _ _ _ x y).trans_eq (by simp)
end Sec14
end FinSystem

end CoreLib
