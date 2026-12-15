module

public import Arithmetic.CoreLib.NSActOnOne.DimOfEqDimOfEqLiftSubDimOf

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace NSActOnOne2
open LatticeSystem LatticeSystem.Sub FinSystem
variable {R : Type} [CommRing R] {M N : FinSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section FintypeSubImp
variable (d : FintypeSubImp M N)
theorem map_eq_map13 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
    d.eq53 κ (A.map t) = (d.eq53 ι A).map t := by
  refine (eq282 (d.map_le t A) (le_of_eq ?_)).symm
  rw [d.dimOfEqDimOf, dimOf_eq_map_eq_dimOf (pullback_bot_sub_eq2 h), dimOf_eq_map_eq_dimOf (pullback_bot_sub_eq2 h), d.dimOfEqDimOf]

theorem piProd_eq_piProd_eq_gt {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.eq53 (ι × J) (Sub.piProd A) = Sub.piProd fun j => d.eq53 ι (A j) := by
  refine eq282 (fun x hx => Sub.mem_piProd_one_iff_eq_gt.2 fun j => ?_) (le_of_eq ?_)
  · have le : Sub.piProd A ≤ (A j).pullback (selMat R fun i => (i, j)) := fun y hy => mem_pullback_selMat_one.2 (Sub.mem_piProd_one_iff_eq_gt.1 hy j)
    exact mem_pullback_selMat_one.1 (d.le_comap _ _ ((d.eq53 _).mono le hx))
  · simp only [d.dimOfEqDimOf, dimOf_piProd_sub_eq]

end FintypeSubImp

section Sec14
variable {b a : M.Sub Unit} {h : b ≤ a}
def fn216 (X : (M.theoremFintypeImp b a h).Sub ι) : M.Sub ι := fn19 (LatticeSystemStrictFintypeSubRel.lift X)

theorem eq476 (X Y : (M.theoremFintypeImp b a h).Sub ι) : fn216 (X ⊓ Y) = fn216 X ⊓ fn216 Y :=
  (congrArg fn19 (LatticeSystemStrictFintypeSubRel.lift_eq_lift X Y)).trans (eq450 _ _)

theorem eq435 (X Y : (M.theoremFintypeImp b a h).Sub ι) : fn216 (X ⊔ Y) = fn216 X ⊔ fn216 Y :=
  (congrArg fn19 (LatticeSystemStrictFintypeSubRel.lift_eq_lift2 X Y)).trans (eq304 _ _)

theorem top_sub_eq_pow : fn216 (⊤ : (M.theoremFintypeImp b a h).Sub ι) = a.pow ι := (congrArg fn19 LatticeSystemStrictFintypeSubRel.lift_top_eq_top).trans (eqGt_eq_pow a)

theorem bot_sub_eq_pow : fn216 (⊥ : (M.theoremFintypeImp b a h).Sub ι) = b.pow ι := (congrArg fn19 LatticeSystemStrictFintypeSubRel.lift_bot_eq_bot).trans (eqGt_eq_pow b)

theorem map_eq_map11 (t : Matrix κ ι R) (X : (M.theoremFintypeImp b a h).Sub ι) :
    fn216 (X.map t : (M.theoremFintypeImp b a h).Sub κ) = (fn216 X).map t ⊔ b.pow κ :=
  (congrArg fn19 (lift_map_sub_eq_lift_map t X)).trans (by rw [eq304, map_eq_map10, eqGt_eq_pow, fn216])

theorem eq230 (t : Matrix κ ι R) (X : (M.theoremFintypeImp b a h).Sub κ) :
    fn216 (X.pullback t : (M.theoremFintypeImp b a h).Sub ι) = (fn216 X).pullback t ⊓ a.pow ι :=
  (congrArg fn19 (lift_pullback_sub_eq_lift_pullback t X)).trans (by rw [eq450, pullback_eq_pullback2, eqGt_eq_pow, fn216])

theorem pow_le8 (X : (M.theoremFintypeImp b a h).Sub ι) : b.pow ι ≤ fn216 X :=
  (eqGt_eq_pow b).symm.trans_le (le262 (eqGt_le_lift X))

theorem le_pow22 (X : (M.theoremFintypeImp b a h).Sub ι) : fn216 X ≤ a.pow ι :=
  (le262 (lift_le_eqGt X)).trans_eq (eqGt_eq_pow a)

theorem dimOf_eq_dimOf_sub (X : (M.theoremFintypeImp b a h).Sub ι) : dimOf X = dimOf (fn216 X) - dimOf (M := M) (b.pow ι) := by
  rw [fn216, dimOf_eq_dimOf4, ← eqGt_eq_pow, dimOf_eq_dimOf4]
  exact dimOf_eq_dimOf_eq_lift_sub_dimOf X

theorem eqPullback_eq_pow (S : M.Sub ι) : fn216 (eqPullbackSelMat h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (congrArg fn19 (LatticeSystemStrictFintypeSubRel.lift_eq_eqGt _)).trans (by rw [eq304, eq450, pullback_selMat_eq_gt, eqGt_eq_pow, eqGt_eq_pow])
end Sec14

variable (C : M.FinAddOne)
theorem aux504 (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ

def fn256 (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.eq53.Sub ι) : M.Sub (ι × Unit × Fin C.n) := LatticeSystemStrictFintypeSubRel.lift X

variable {C} in
theorem lift_le_lift_le {X Y : C.eq53.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := LatticeSystemStrictFintypeSubRel.lift_le_lift_le

variable {C} in
theorem eq384 {X Y : C.eq53.Sub ι} (h : lift C X = lift C Y) : X = Y := LatticeSystemStrictFintypeSubRel.injective_lift h

theorem lift_eq_lift (X Y : C.eq53.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := LatticeSystemStrictFintypeSubRel.lift_eq_lift X Y

theorem lift_eq_lift2 (X Y : C.eq53.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := LatticeSystemStrictFintypeSubRel.lift_eq_lift2 X Y

theorem lift_top_eq_top : lift C (⊤ : C.eq53.Sub ι) = fn170 fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  LatticeSystemStrictFintypeSubRel.lift_top_eq_top.trans (piProd_eqGt_eq_gt_pow _)

theorem lift_bot_eq_bot : lift C (⊥ : C.eq53.Sub ι) = fn170 fun j : Fin C.n => (C.c j.succ).pow ι :=
  LatticeSystemStrictFintypeSubRel.lift_bot_eq_bot.trans (piProd_eqGt_eq_gt_pow _)

theorem lift_defFin_eq (S : M.Sub ι) : lift C (C.defFinAddEq ι S) = fn170 (fn256 C S) :=
  eq213 fun x => (C.mem_lift_defFin_one S x).trans mem_one_iff_eq_gt_mem_one3.symm

theorem dimOf_eq_sum_dimOf_sub_dimOf_eq {X : C.eq53.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = fn170 Y) :
    dimOf X = ∑ j, (dimOf (Y j) - dimOf (M := M) ((C.c j.succ).pow ι)) := by
  rw [Finset.sum_sub_distrib, ← dimOf_eq_sum_dimOf, ← dimOf_eq_sum_dimOf, ← h, ← piProd_eqGt_eq_gt_pow]
  exact dimOf_eq_dimOf_eq_lift_sub_dimOf X

theorem dimOf_defFin_eq_sum (S T : M.Sub ι) : dimOf (C.defFinAddEq ι S ⊓ C.defFinAddEq ι T) =
    ∑ j, (dimOf (fn256 C S j ⊓ fn256 C T j) - dimOf (M := M) ((C.c j.succ).pow ι)) :=
  dimOf_eq_sum_dimOf_sub_dimOf_eq C (by rw [lift_eq_lift, lift_defFin_eq, lift_defFin_eq, eq_gt_eq12])

theorem dimOf_defFin_eq_dimOf (S T : M.Sub ι) : dimOf (C.defFinAddEq ι S ⊓ C.defFinAddEq ι T) =
    ∑ j, dimOf (eqPullbackSelMat (aux504 C j) ι S ⊓ eqPullbackSelMat (aux504 C j) ι T) := by
  rw [dimOf_defFin_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dimOf_eq_dimOf_sub, eq476, eqPullback_eq_pow, eqPullback_eq_pow, fn256, fn256]

theorem app_eq7 {G : Type} [Group G] (a : FinSystem.SysAction G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : FinSystem.SysAction G C.eq53, C.eq54.FintypeSubAppEqApp a b ∧
      ∀ g ι [Fintype ι] S, LatticeSystemStrictFintypeSubRel.lift ((b.hom g).app ι S) = (a.hom g).app _ (LatticeSystemStrictFintypeSubRel.lift S) := by
  obtain ⟨b, hb⟩ := a.toSysAction.eq449 C.piProd_fin_eq_gt (fun g => by simp only [Hom.app_piProd_eq_piProd_eq_gt_app, h])
    (fun g => by simp only [Hom.app_piProd_eq_piProd_eq_gt_app, h])
  refine ⟨⟨b, fun g => fintypeSub6 fun ι _ S T =>
    (congrArg₂ M.rel (hb g ι S) (hb g ι T)).trans ((a.fintypeSub4 g).rel _ _)⟩, fun g ι _ S => ?_, hb⟩
  refine eq384 ((lift_defFin_eq C _).trans (Eq.trans ?_ (hb g ι (C.defFinAddEq ι S)).symm))
  change _ = (a.hom g).app _ (lift C (C.defFinAddEq ι S))
  rw [lift_defFin_eq, app_eq_gt_app2]
  simp only [fn256, Hom.appEqApp2, Hom.app_eq_app, Hom.app_pow_eq_app, h]
  rfl

theorem dimOf_eq_defFin_eq_dimOf (S : M.Sub ι) : dimOf (C.defFinAddEq ι S) = dimOf S := C.eq54.dimOfEqDimOf ι S

theorem isCompl_defFin_unit_defFin {X Y : M.Sub Unit} (h : IsCompl X Y) (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.defFinAddEq Unit X) (C.defFinAddEq Unit Y) := by
  have sup : C.defFinAddEq Unit X ⊔ C.defFinAddEq Unit Y = ⊤ := by
    refine top_unique (lift_le_lift_le.1 ?_)
    rw [lift_top_eq_top, lift_eq_lift2, lift_defFin_eq, lift_defFin_eq, ← eq_gt_eq6]
    refine le260 fun j => ?_
    simp only [fn256, pow_unit_eq2]
    exact (hc _).le.trans (sup_le_sup ((inf_comm _ _).le.trans le_sup_left) ((inf_comm _ _).le.trans le_sup_left))
  refine ⟨disjoint_iff.2 (ValLattice.eq_bot6 ?_), codisjoint_iff.2 sup⟩
  have h₁ := dimOf_add_dimOf_eq_dimOf_add_dimOf (C.defFinAddEq Unit X) (C.defFinAddEq Unit Y)
  have h₂ := dimOf_add_dimOf_eq_dimOf_add_dimOf X Y
  have h₃ : dimOf (⊤ : C.eq53.Sub Unit) = dimOf (⊤ : M.Sub Unit) :=
    (congrArg dimOf (C.eq54.top_eq _)).symm.trans (dimOf_eq_defFin_eq_dimOf C ⊤)
  rw [sup, dimOf_eq_defFin_eq_dimOf, dimOf_eq_defFin_eq_dimOf] at h₁
  rw [h.sup_eq_top, h.inf_eq_bot, dimOf_bot_sub_eq] at h₂
  rw [eq_dimOf]
  linarith

theorem opposite6 {n n' : M.F} (h : RFiltration.Opposite n n') (hc : ∀ j, RFiltration.Pred37 n n' (C.c j)) :
    RFiltration.Opposite (C.fn239 n) (C.fn239 n') := by
  have atoms : {a : ℝ | 0 < n.lawOn {a}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := n.lawOn) measurable_id
  refine RFiltration.opposite4 (atoms.dense_compl ℝ) fun a ha => ?_
  have ha : n.lawOn {a} = 0 := by simpa using ha
  exact isCompl_defFin_unit_defFin C (h.isCompl5 ha) fun j => (h.pred_iff2 _).1 (hc j) a ha
end NSActOnOne2

end CoreLib
