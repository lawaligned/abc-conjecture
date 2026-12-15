module

public import Arithmetic.CoreLib.FinSystem.FintypeSubImp
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf
public import Arithmetic.CoreLib.FinSystem.MemIInfOneIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace NSActOnOne2
open LatticeSystem LatticeSystem.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def oneMulKroneckerMap (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem actOn_oneMul_eq_gt_actOn_eq_gt {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ] (t : Matrix κ ι R)
    (x : ι × μ → W) (k : κ) (m : μ) : actOn W (oneMulKroneckerMap μ t) x (k, m) = actOn W t (fun i => x (i, m)) k := by
  classical
  simp [oneMulKroneckerMap, actOn_eq_sum_smul, Fintype.sum_prod_type, Matrix.one_apply]

section Struct4
variable {M N : LatticeSystem.{u} R}
def fn170 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.piProd Y).pullback (selMat R fun p : ι × J => (p.1, (), p.2))

theorem mem_one_iff_eq_gt_mem_one3 {Y : J → M.Sub ι} {x} : x ∈ (fn170 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  mem_pullback_selMat_one.trans mem_piProd_one_iff_eq_gt

theorem le260 {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : fn170 Y ≤ fn170 Z := aux293 _ (piProd_le_piProd h)

theorem eq_gt_eq12 (Y Z : J → M.Sub ι) : fn170 (fun j => Y j ⊓ Z j) = fn170 Y ⊓ fn170 Z := by
  rw [fn170, piProd_eq_gt_eq_piProd, Sub.pullback_eq_pullback, fn170, fn170]

theorem eq_gt_eq6 (Y Z : J → M.Sub ι) : fn170 (fun j => Y j ⊔ Z j) = fn170 Y ⊔ fn170 Z := by
  refine le_antisymm (fun x hx => ?_) (sup_le (le260 fun _ => le_sup_left) (le260 fun _ => le_sup_right))
  choose a ha b hb e using fun j => mem_one_iff_exists_mem_one_exists.1 (mem_one_iff_eq_gt_mem_one3.1 hx j)
  exact mem_one_iff_exists_mem_one_exists.2 ⟨fun p => a p.2.2 p.1, mem_one_iff_eq_gt_mem_one3.2 ha, fun p => b p.2.2 p.1, mem_one_iff_eq_gt_mem_one3.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem piProd_eqGt_eq_gt_pow (U : J → M.Sub Unit) : (Sub.piProd U).eqGt15 ι = fn170 fun j => (U j).pow ι :=
  eq213 fun x => by
    simp only [mem_eqGt_one_iff_eq_gt, mem_one_iff_eq_gt_mem_one3, mem_one_iff_eq_gt_mem]
    exact (forall_congr' fun _ => Sub.mem_piProd_one_iff_eq_gt).trans forall_comm

theorem eq_gt_pullback_eq (t : Matrix κ ι R) (Y : J → M.Sub κ) : fn170 (fun j => (Y j).pullback t) =
    (fn170 Y).pullback (oneMulKroneckerMap (Unit × J) t) :=
  eq213 fun x => by simp only [mem_one_iff_eq_gt_mem_one3, Sub.mem_pullback_one_iff_actOn_mem_one, actOn_oneMul_eq_gt_actOn_eq_gt]

theorem eq_gt_map_eq_map_oneMul_unit (t : Matrix κ ι R) (Y : J → M.Sub ι) : fn170 (fun j => (Y j).map t) =
    (fn170 Y).map (oneMulKroneckerMap (Unit × J) t) := by
  refine eq213 fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun j => Sub.mem_map_one_iff_exists_mem_one.1 (mem_one_iff_eq_gt_mem_one3.1 hy j)
    refine ⟨fun p => x p.2.2 p.1, mem_one_iff_eq_gt_mem_one3.2 hx, funext fun p => ?_⟩
    exact (actOn_oneMul_eq_gt_actOn_eq_gt t (fun p : ι × Unit × J => x p.2.2 p.1) p.1 p.2).trans (congrFun (e p.2.2) p.1)
  · rintro ⟨x, hx, rfl⟩
    exact mem_one_iff_eq_gt_mem_one3.2 fun j => ⟨_, mem_one_iff_eq_gt_mem_one3.1 hx j, funext fun k => (actOn_oneMul_eq_gt_actOn_eq_gt t x k ((), j)).symm⟩

theorem app_eq_gt_app2 (φ : M.Hom N) (Y : J → M.Sub ι) : φ.app _ (fn170 Y) = fn170 fun j => φ.app ι (Y j) := by
  rw [fn170, φ.fintypeMatrix3, φ.app_piProd_eq_piProd_eq_gt_app, fn170]

def fn19 (X : M.Sub (ι × Unit)) : M.Sub ι := X.pullback (selMat R Prod.fst)

theorem mem_one_iff_unit {X : M.Sub (ι × Unit)} {x} : x ∈ (fn19 X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := mem_pullback_selMat_one

theorem le262 {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : fn19 X ≤ fn19 Y := aux293 _ h

theorem eq450 (X Y : M.Sub (ι × Unit)) : fn19 (X ⊓ Y) = fn19 X ⊓ fn19 Y := Sub.pullback_eq_pullback _ X Y

theorem eq304 (X Y : M.Sub (ι × Unit)) : fn19 (X ⊔ Y) = fn19 X ⊔ fn19 Y := by
  refine le_antisymm (fun x hx => ?_) (sup_le (le262 le_sup_left) (le262 le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := mem_one_iff_exists_mem_one_exists.1 (mem_one_iff_unit.1 hx)
  exact mem_one_iff_exists_mem_one_exists.2 ⟨fun i => a (i, ()), mem_one_iff_unit.2 ha, fun i => b (i, ()), mem_one_iff_unit.2 hb,
    funext fun i => congrFun e (i, ())⟩

theorem eqGt_eq_pow (U : M.Sub Unit) : fn19 (U.eqGt15 ι) = U.pow ι :=
  eq213 fun x => by simp only [mem_one_iff_unit, mem_eqGt_one_iff_eq_gt, mem_one_iff_eq_gt_mem]

theorem pullback_selMat_eq_gt (S : M.Sub ι) : fn19 (S.pullback (selMat R fun i => (i, ()))) = S :=
  eq213 fun _ => mem_one_iff_unit.trans mem_pullback_selMat_one

theorem pullback_eq_pullback2 (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    fn19 (X.pullback (oneMulKroneckerMap Unit t)) = (fn19 X).pullback t :=
  eq213 fun x => by
    rw [mem_one_iff_unit, Sub.mem_pullback_one_iff_actOn_mem_one, Sub.mem_pullback_one_iff_actOn_mem_one, mem_one_iff_unit]
    exact iff_of_eq (congrArg (· ∈ X.1) (funext fun p => actOn_oneMul_eq_gt_actOn_eq_gt t _ p.1 p.2))

theorem map_eq_map10 (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    fn19 (X.map (oneMulKroneckerMap Unit t)) = (fn19 X).map t := by
  refine eq213 fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := Sub.mem_map_one_iff_exists_mem_one.1 (mem_one_iff_unit.1 hy)
    exact ⟨fun i => x (i, ()), mem_one_iff_unit.2 hx, funext fun k => (actOn_oneMul_eq_gt_actOn_eq_gt t x k ()).symm.trans (congrFun e (k, ()))⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_one_iff_unit.2 ⟨_, mem_one_iff_unit.1 hx, funext fun p => actOn_oneMul_eq_gt_actOn_eq_gt t _ p.1 p.2⟩
end Struct4

section Sec117
open FinSystem
variable {M : FinSystem.{u} R}

theorem dimOf_eq_sum_dimOf (Y : J → M.Sub ι) : dimOf (M := M) (fn170 Y) = ∑ j, dimOf (Y j) :=
  (dimOf_eq_pullback_eq_dimOf ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) _).trans (dimOf_piProd_sub_eq Y)

theorem dimOf_eq_dimOf4 (X : M.Sub (ι × Unit)) : dimOf (M := M) (fn19 X) = dimOf X := dimOf_eq_pullback_eq_dimOf (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem eqGt_le_lift (S : (M.toLatticeSystemStrictFintypeSubRel.fn148 A B hBA h).Sub ι) : B.eqGt15 ι ≤ LatticeSystemStrictFintypeSubRel.lift S :=
  LatticeSystemStrictFintypeSubRel.lift_bot_eq_bot.symm.trans_le (LatticeSystemStrictFintypeSubRel.lift_le_lift_le.2 bot_le)

theorem lift_le_eqGt (S : (M.toLatticeSystemStrictFintypeSubRel.fn148 A B hBA h).Sub ι) : LatticeSystemStrictFintypeSubRel.lift S ≤ A.eqGt15 ι :=
  (LatticeSystemStrictFintypeSubRel.lift_le_lift_le.2 le_top).trans_eq LatticeSystemStrictFintypeSubRel.lift_top_eq_top

theorem lift_map_sub_eq_lift_map (t : Matrix J ι R) (S : (M.toLatticeSystemStrictFintypeSubRel.fn148 A B hBA h).Sub ι) :
    LatticeSystemStrictFintypeSubRel.lift (S.map t : (M.toLatticeSystemStrictFintypeSubRel.fn148 A B hBA h).Sub J) = (LatticeSystemStrictFintypeSubRel.lift S).map (oneMulKroneckerMap κ t) ⊔ B.eqGt15 J := LatticeSystemStrictFintypeSubRel.lift_map_sub_eq_lift_map t S

theorem lift_pullback_sub_eq_lift_pullback (t : Matrix J ι R) (S : (M.toLatticeSystemStrictFintypeSubRel.fn148 A B hBA h).Sub J) :
    LatticeSystemStrictFintypeSubRel.lift (S.pullback t : (M.toLatticeSystemStrictFintypeSubRel.fn148 A B hBA h).Sub ι) = (LatticeSystemStrictFintypeSubRel.lift S).pullback (oneMulKroneckerMap κ t) ⊓ A.eqGt15 ι :=
  LatticeSystemStrictFintypeSubRel.lift_pullback_sub_eq_lift_pullback t S

theorem dimOf_eq_dimOf_eq_lift_sub_dimOf (S : (M.toLatticeSystemStrictFintypeSubRel.fn148 A B hBA h).Sub ι) :
    dimOf S = dimOf (M := M) (LatticeSystemStrictFintypeSubRel.lift S) - dimOf (M := M) (B.eqGt15 ι) :=
  (LatticeSystemStrictFintypeSubRel.dimOf_eq_rel_lift S).trans (rel_toReal_eq_dimOf (eqGt_le_lift S))
end Sec117
end NSActOnOne2

end CoreLib
