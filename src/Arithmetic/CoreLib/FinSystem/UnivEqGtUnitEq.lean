module

public import Arithmetic.CoreLib.FinSystem.NrmUnitEqNrm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem.Sub
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem pow_unit_eq (U : M.Sub Unit) : U.pow Unit = U :=
  Sub.ext fun _ => mem_one_iff_eq_gt_mem.trans ⟨fun h => h (), fun h _ => h⟩

def fn170 (T : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.piProd T).pullback (selMat R fun p : ι × J => (p.1, (), p.2))

theorem mem_one_iff_eq_gt_mem_one3 {T : J → M.Sub ι} {x} : x ∈ (fn170 T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 :=
  mem_pullback_selMat_one.trans mem_piProd_one_iff_eq_gt

theorem eq_gt_eq12 (S T : J → M.Sub ι) : fn170 S ⊓ fn170 T = fn170 fun j => S j ⊓ T j :=
  Sub.ext fun x => by simp only [one_eq_one3, Submodule.mem_inf, mem_one_iff_eq_gt_mem_one3, forall_and]

theorem le260 {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : fn170 S ≤ fn170 T := aux293 _ (piProd_le_piProd h)

theorem eq_gt_eq6 (S T : J → M.Sub ι) : fn170 S ⊔ fn170 T = fn170 fun j => S j ⊔ T j := by
  refine le_antisymm (sup_le (le260 fun _ => le_sup_left) (le260 fun _ => le_sup_right)) fun x hx => ?_
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_one_iff_eq_gt_mem_one3.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, mem_one_iff_eq_gt_mem_one3.2 ha, fun p => b p.2.2 p.1, mem_one_iff_eq_gt_mem_one3.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem piProd_eqGt_eq_gt_pow (U : J → M.Sub Unit) : (Sub.piProd U).eqGt15 ι = fn170 fun j => (U j).pow ι :=
  Sub.ext fun x => by
    simp only [mem_eqGt_one_iff_eq_gt, mem_piProd_one_iff_eq_gt, mem_one_iff_eq_gt_mem_one3, mem_one_iff_eq_gt_mem]
    exact forall_comm

theorem _root_.CoreLib.LatticeSystem.Hom.app_eq_gt_app2 {N : LatticeSystem.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (fn170 T) = fn170 fun j => φ.app ι (T j) := by
  rw [fn170, φ.fintypeMatrix3, φ.app_piProd_eq_piProd_eq_gt_app, fn170]
end LatticeSystem.Sub

namespace LatticeSystemStrictFintypeSubRel
variable {R : Type} [CommRing R] {M : LatticeSystemStrictFintypeSubRel.{u} R} {κ : Type} [Fintype κ] {A B : M.toLatticeSystem.Sub κ} {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem mem_lift_pow_sub (U : (M.fn148 A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.fn148 A B hBA h).Sub ι)).1 ↔ ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨e, hx⟩ i => ⟨fun _ => e i, LatticeSystem.Sub.mem_one_iff_eq_gt_mem.1 hx i⟩,
    fun hx => ⟨fun i => (hx i).1 (), LatticeSystem.Sub.mem_one_iff_eq_gt_mem.2 fun i => (hx i).2⟩⟩
end LatticeSystemStrictFintypeSubRel

namespace FinSystem.FinAddOne
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} (C : M.FinAddOne) {ι : Type} [Fintype ι]
open LatticeSystem.Sub MetricCone

def fn216 (S : C.eq53.Sub ι) : M.Sub (ι × Unit × Fin C.n) := LatticeSystemStrictFintypeSubRel.lift S
theorem le_iff_le5 {S T : C.eq53.Sub ι} : C.fn216 S ≤ C.fn216 T ↔ S ≤ T := LatticeSystemStrictFintypeSubRel.lift_le_lift_le
theorem injective13 : Function.Injective (C.fn216 (ι := ι)) := LatticeSystemStrictFintypeSubRel.injective_lift
theorem eq476 (S T : C.eq53.Sub ι) : C.fn216 (S ⊓ T) = C.fn216 S ⊓ C.fn216 T := LatticeSystemStrictFintypeSubRel.lift_eq_lift S T
theorem eq435 (S T : C.eq53.Sub ι) : C.fn216 (S ⊔ T) = C.fn216 S ⊔ C.fn216 T := LatticeSystemStrictFintypeSubRel.lift_eq_lift2 S T

theorem defFin_eq_gt_castSucc (S : M.Sub ι) :
    C.fn216 (C.defFinAddEq ι S) = fn170 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι :=
  LatticeSystem.Sub.ext fun x => (C.mem_lift_defFin_one S x).trans mem_one_iff_eq_gt_mem_one3.symm

theorem succ_pow_le_castSucc (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι := pow_le_pow6 (C.aux504 j)

theorem defFin_eq_defFin {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.defFinAddEq ι (S ⊓ T) = C.defFinAddEq ι S ⊓ C.defFinAddEq ι T := by
  refine C.injective13 ?_
  rw [eq476, defFin_eq_gt_castSucc, defFin_eq_gt_castSucc, defFin_eq_gt_castSucc, eq_gt_eq12]
  refine congrArg fn170 (funext fun j => ?_)
  have l := C.succ_pow_le_castSucc (ι := ι) j
  rcases h j.succ with e | e
  · rw [sup_eq_left.2 (le_inf e l), sup_comm (S ⊓ _), sup_inf_assoc_of_le _ (le_inf e l), sup_comm]
    congr 1; ac_rfl
  · rw [sup_eq_right.2 ((inf_le_left.trans inf_le_right).trans e), sup_eq_right.2 (inf_le_left.trans e),
      inf_eq_right.2 le_sup_right]

theorem joint_eq_joint (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    RFiltration.joint (C.fn239 x) (C.fn239 y) = RFiltration.joint x y :=
  RFiltration.joint_eq _ _ fun a b => by
    rw [RFiltration.joint_real_ici_eq_step]
    exact (C.eq54.dimOfEqDimOf Unit _).symm.trans
      (congrArg dimOf (C.defFin_eq_defFin fun j => by rw [pow_unit_eq]; exact h j b))

theorem inner__eq_inner_9 (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    inner_ (C.fn239 x) (C.fn239 y) = inner_ x y := by rw [RFiltration.inner__eq, RFiltration.inner__eq, C.joint_eq_joint x h]

open Classical in
def castSuccSuccTheorem (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit := if p j then C.c j.castSucc else C.c j.succ

theorem succ_le_castSucc (p) (j : Fin C.n) : C.c j.succ ≤ C.castSuccSuccTheorem p j := by
  rw [castSuccSuccTheorem]; split_ifs; exacts [C.aux504 j, le_rfl]
theorem castSucc_le_castSucc (p) (j : Fin C.n) : C.castSuccSuccTheorem p j ≤ C.c j.castSucc := by
  rw [castSuccSuccTheorem]; split_ifs; exacts [le_rfl, C.aux504 j]
theorem castSucc_eq_castSucc {p} {j : Fin C.n} (h : p j) : C.castSuccSuccTheorem p j = C.c j.castSucc := ite_eq_left h
theorem castSucc_eq_succ {p} {j : Fin C.n} (h : ¬p j) : C.castSuccSuccTheorem p j = C.c j.succ := ite_eq_right h

def eq7 (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.eq53.Sub ι :=
  LatticeSystemStrictFintypeSubRel.eq52 C.piProd_fin_eq_gt (rel_ne6 _ _) (fn170 fun j => (C.castSuccSuccTheorem p j).pow ι)

theorem top_sub_eq_pow : C.fn216 (⊤ : C.eq53.Sub ι) = fn170 fun j => (C.c j.castSucc).pow ι :=
  LatticeSystemStrictFintypeSubRel.lift_top_eq_top.trans (piProd_eqGt_eq_gt_pow _)
theorem bot_sub_eq_pow : C.fn216 (⊥ : C.eq53.Sub ι) = fn170 fun j => (C.c j.succ).pow ι :=
  LatticeSystemStrictFintypeSubRel.lift_bot_eq_bot.trans (piProd_eqGt_eq_gt_pow _)

theorem eq_gt_castSucc_pow (p : Fin C.n → Prop) : C.fn216 (C.eq7 ι p) = fn170 fun j => (C.castSuccSuccTheorem p j).pow ι := by
  refine (LatticeSystemStrictFintypeSubRel.lift_eq_eqGt _).trans ?_
  rw [piProd_eqGt_eq_gt_pow, piProd_eqGt_eq_gt_pow, inf_eq_left.2 (le260 fun j => pow_le_pow6 (C.castSucc_le_castSucc p j)),
    sup_eq_left.2 (le260 fun j => pow_le_pow6 (C.succ_le_castSucc p j))]

theorem unit_pow_eq (p : Fin C.n → Prop) : (C.eq7 Unit p).pow ι = C.eq7 ι p := by
  refine C.injective13 (LatticeSystem.Sub.ext fun x => (LatticeSystemStrictFintypeSubRel.mem_lift_pow_sub _ x).trans ?_)
  change (∀ i, _ ∈ (C.fn216 (C.eq7 Unit p)).1) ↔ _
  simp only [eq_gt_castSucc_pow, mem_one_iff_eq_gt_mem_one3, mem_one_iff_eq_gt_mem, forall_const]
  exact forall_comm

theorem eq404 (p q : Fin C.n → Prop) : C.eq7 ι p ⊔ C.eq7 ι q = C.eq7 ι fun j => p j ∨ q j := by
  refine C.injective13 ?_
  rw [eq435, eq_gt_castSucc_pow, eq_gt_castSucc_pow, eq_gt_castSucc_pow, eq_gt_eq6]
  refine congrArg fn170 (funext fun j => ?_)
  rw [← pow_eq_pow2]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [castSuccSuccTheorem, hp, hq, C.aux504 j]

theorem eq_gt_and2 (p q : Fin C.n → Prop) : C.eq7 ι p ⊓ C.eq7 ι q = C.eq7 ι fun j => p j ∧ q j := by
  refine C.injective13 ?_
  rw [eq476, eq_gt_castSucc_pow, eq_gt_castSucc_pow, eq_gt_castSucc_pow, eq_gt_eq12]
  refine congrArg fn170 (funext fun j => ?_)
  rw [← pow_eq_pow3]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [castSuccSuccTheorem, hp, hq, C.aux504 j]

theorem eq_top11 {p : Fin C.n → Prop} (h : ∀ j, p j) : C.eq7 ι p = ⊤ :=
  C.injective13 (by simp only [eq_gt_castSucc_pow, top_sub_eq_pow, C.castSucc_eq_castSucc (h _)])
theorem eq_bot9 {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.eq7 ι p = ⊥ :=
  C.injective13 (by simp only [eq_gt_castSucc_pow, bot_sub_eq_pow, C.castSucc_eq_succ (h _)])

theorem iSup_mem_iSup_eq (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.eq7 ι (· = j) = C.eq7 ι fun j => j ∈ s ∧ p j := by
  induction s using Finset.induction_on with
  | empty => simp [C.eq_bot9]
  | insert k s _ ih =>
    rw [Finset.iSup_insert, ih]
    by_cases h : p k
    · rw [iSup_pos h, eq404]
      congr 1; ext j; simp only [Finset.mem_insert]; grind
    · rw [iSup_neg h, bot_sup_eq]
      congr 1; ext j; simp only [Finset.mem_insert]; grind

theorem defFin_eq_defFin4 (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.defFinAddEq ι S = C.defFinAddEq ι S ⊓ C.eq7 ι p ⊔ C.defFinAddEq ι S ⊓ C.eq7 ι q := by
  refine le_antisymm (C.le_iff_le5.1 ?_) (sup_le inf_le_left inf_le_left)
  rw [eq435, eq476, eq476, defFin_eq_gt_castSucc, eq_gt_castSucc_pow, eq_gt_castSucc_pow, eq_gt_eq12, eq_gt_eq12, eq_gt_eq6]
  refine le260 fun j => ?_
  have l : S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
    sup_le inf_le_right (C.succ_pow_le_castSucc j)
  rcases h j with e | e
  · exact le_sup_of_le_left (le_inf le_rfl (by rwa [C.castSucc_eq_castSucc e]))
  · exact le_sup_of_le_right (le_inf le_rfl (by rwa [C.castSucc_eq_castSucc e]))

def univEqGtUnitEq (v : Fin C.n → ℝ) : C.eq53.F := RFiltration.fn251 Finset.univ (fun j => C.eq7 Unit (· = j)) v (by
  simpa [C.eq_top11] using C.iSup_mem_iSup_eq (ι := Unit) Finset.univ fun _ => True)

theorem univEq_step_eq_unit (v : Fin C.n → ℝ) (a : ℝ) : (C.univEqGtUnitEq v).step a = C.eq7 Unit fun j => a ≤ v j := by
  rw [univEqGtUnitEq, RFiltration.step_eq_iSup_mem, iSup_mem_iSup_eq]; simp

theorem univEq_step_eq_gt (v : Fin C.n → ℝ) (a : ℝ) : (eq61 ι (C.univEqGtUnitEq v)).step a = C.eq7 ι fun j => a ≤ v j := by
  rw [step_eq_step_pow, univEq_step_eq_unit, unit_pow_eq]

theorem isCompl_eq_gt_le {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.eq7 ι fun j => a ≤ v j) (C.eq7 ι fun j => -a ≤ -v j) := by
  constructor
  · rw [disjoint_iff, eq_gt_and2]
    exact C.eq_bot9 fun j h => ha ⟨j, le_antisymm (neg_le_neg_iff.1 h.2) h.1⟩
  · rw [codisjoint_iff, eq404]
    exact C.eq_top11 fun j => (le_total a (v j)).imp_right neg_le_neg

theorem opposite_univEq_eq_gt (v : Fin C.n → ℝ) : RFiltration.Opposite (C.univEqGtUnitEq v) (C.univEqGtUnitEq fun j => -v j) :=
  RFiltration.opposite4 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [univEq_step_eq_unit, univEq_step_eq_unit]; exact C.isCompl_eq_gt_le ha

theorem opposite_univEq_eq_gt_sub (v : Fin C.n → ℝ) : RFiltration.Opposite (eq61 ι (C.univEqGtUnitEq v)) (eq61 ι (C.univEqGtUnitEq fun j => -v j)) :=
  RFiltration.opposite4 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [univEq_step_eq_gt, univEq_step_eq_gt]; exact C.isCompl_eq_gt_le ha

theorem pred_univEq_eq_gt_sub_defFin (v : Fin C.n → ℝ) (S : M.Sub ι) :
    RFiltration.Pred37 (eq61 ι (C.univEqGtUnitEq v)) (eq61 ι (C.univEqGtUnitEq fun j => -v j)) (C.defFinAddEq ι S) :=
  ((C.opposite_univEq_eq_gt_sub v).pred_iff2 _).2 fun a _ => by
    rw [univEq_step_eq_gt, univEq_step_eq_gt]
    exact C.defFin_eq_defFin4 S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem pred_univEq_eq_gt (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    RFiltration.Pred37 (C.univEqGtUnitEq v) (C.univEqGtUnitEq fun j => -v j) (C.defFinAddEq Unit S) :=
  ((C.opposite_univEq_eq_gt v).pred_iff2 _).2 fun a _ => by
    rw [univEq_step_eq_unit, univEq_step_eq_unit]
    exact C.defFin_eq_defFin4 S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem eq_univEq {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.fn239 V = C.univEqGtUnitEq v := by
  refine RFiltration.ext (funext fun a => C.injective13 ?_)
  rw [univEq_step_eq_unit, eq_gt_castSucc_pow]
  refine (C.defFin_eq_gt_castSucc _).trans (congrArg fn170 (funext fun j => ?_))
  simp only [pow_unit_eq]
  rcases le_or_gt a (v j) with e | e
  · rw [C.castSucc_eq_castSucc e, inf_eq_right.2 ((h₁ j).trans (V.anti e)), sup_eq_left.2 (C.aux504 j)]
  · rw [C.castSucc_eq_succ e.not_ge, sup_eq_right.2 (inf_le_left.trans (h₂ j a e))]

theorem unit_univEq_eq_univEq {G : Type} [Group G] {a : SysAction G M} {b : SysAction G C.eq53}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, LatticeSystemStrictFintypeSubRel.lift ((b.hom g).app ι S) = (a.hom g).app _ (LatticeSystemStrictFintypeSubRel.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.unit2 g (C.univEqGtUnitEq v) = C.univEqGtUnitEq v := by
  refine RFiltration.ext (funext fun t => C.injective13 ?_)
  refine (hb g Unit _).trans ?_
  change (a.hom g).app _ (C.fn216 _) = C.fn216 _
  rw [univEq_step_eq_unit, eq_gt_castSucc_pow, LatticeSystem.Hom.app_eq_gt_app2]
  refine congrArg fn170 (funext fun j => ?_)
  rw [LatticeSystem.Hom.app_pow_eq_app, castSuccSuccTheorem, apply_ite ((a.hom g).app Unit), ha, ha]
end FinSystem.FinAddOne

end CoreLib
