module

public import Arithmetic.CoreLib.FinSystem.Isometry
import Arithmetic.CoreLib.NSActOnOne.TendstoEqGtSumAtTopZero
import Arithmetic.CoreLib.RFiltration.PushforwardSmulEqSmul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace FinSystem
variable {R : Type} [CommRing R]
theorem fintypeSub_tov747052_eq_gt_mul_rel (M : FinSystem.{u} R) (c : ℝ≥0) : FintypeSubLe M.toLatticeSystem fun A B => c * M.rel A B :=
  NSActOnOne.fintypeSub_tov747052_eq_gt_mul_rel M.toLatticeSystemRelFintypeSubImp c
theorem strictFintype_ofData_tov747052_eq_gt_mul_rel (M : FinSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    StrictFintypeSub (LatticeSystemRelFintypeSubImp.ofData M.toLatticeSystem (fun A B => c * M.rel A B) (fintypeSub_tov747052_eq_gt_mul_rel M c)) :=
  NSActOnOne.strictFintype_ofData_tov747052_eq_gt_mul_rel M c hc _
def fn250 (M : FinSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : FinSystem.{u} R :=
  FinSystem.ofData (LatticeSystemRelFintypeSubImp.ofData M.toLatticeSystem (fun A B => c * M.rel A B) (fintypeSub_tov747052_eq_gt_mul_rel M c)) (strictFintype_ofData_tov747052_eq_gt_mul_rel M c hc)
theorem dimOf_eq_mul_dimOf (M : FinSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    dimOf (M := M.fn250 c hc) S = c * dimOf S := ENNReal.toReal_mul
end FinSystem

namespace LatticeSystemStrictFintypeSubRel
variable {R : Type} [CommRing R] (M : LatticeSystemStrictFintypeSubRel.{u} R) {κ : Type} [Fintype κ] (A B : M.toLatticeSystem.Sub κ) (hBA : B ≤ A)
theorem fintypeSub_eq_gt_rel_carrierEq : FintypeSubLe (LatticeSystem.fn148 A B hBA) fun S T =>
    M.rel (⟨LatticeSystem.carrierEqAbsExists A B S.1, S.2⟩ : M.toLatticeSystem.Sub (_ × κ)) ⟨LatticeSystem.carrierEqAbsExists A B T.1, T.2⟩ :=
  NSActOnOne.fintypeSub_eq_gt_rel_carrierEq M.toLatticeSystemRelFintypeSubImp A B hBA
theorem strictFintype_ofData_eq_gt_rel_carrierEq (h : M.rel A B ≠ ∞) : StrictFintypeSub (LatticeSystemRelFintypeSubImp.ofData (LatticeSystem.fn148 A B hBA) (fun S T =>
    M.rel (⟨LatticeSystem.carrierEqAbsExists A B S.1, S.2⟩ : M.toLatticeSystem.Sub (_ × κ)) ⟨LatticeSystem.carrierEqAbsExists A B T.1, T.2⟩) (fintypeSub_eq_gt_rel_carrierEq M A B hBA)) :=
  NSActOnOne.strictFintype_ofData_eq_gt_rel_carrierEq M A B hBA h _
def fn148 (h : M.rel A B ≠ ∞) : FinSystem.{u} R := FinSystem.ofData (LatticeSystemRelFintypeSubImp.ofData (LatticeSystem.fn148 A B hBA) (fun S T =>
    M.rel (⟨LatticeSystem.carrierEqAbsExists A B S.1, S.2⟩ : M.toLatticeSystem.Sub (_ × κ)) ⟨LatticeSystem.carrierEqAbsExists A B T.1, T.2⟩) (fintypeSub_eq_gt_rel_carrierEq M A B hBA))
  (strictFintype_ofData_eq_gt_rel_carrierEq M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.fn148 A B hBA h).Sub ι) : M.toLatticeSystem.Sub (ι × κ) := LatticeSystem.carrierEqOneDef (hBA := hBA) S
def eq52 (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.toLatticeSystem.Sub (ι × κ)) : (M.fn148 A B hBA h).Sub ι := LatticeSystem.theoremSubCarrierEq hBA X
theorem rel_eq_rel_lift (S T : (M.fn148 A B hBA h).Sub ι) : (M.fn148 A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem lift_le_lift_le {S T : (M.fn148 A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := LatticeSystem.carrierEq_le_carrierEq_iff3
theorem injective_lift : Function.Injective (lift : (M.fn148 A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (lift_le_lift_le.1 e.le) (lift_le_lift_le.1 e.ge)
theorem lift_eq_lift (S T : (M.fn148 A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T := LatticeSystem.carrierEq_eq_carrierEq3 S T
theorem lift_eq_lift2 (S T : (M.fn148 A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T := LatticeSystem.carrierEq_eq_carrierEq4 S T
theorem lift_top_eq_top : lift (⊤ : (M.fn148 A B hBA h).Sub ι) = A.eqGt15 ι := LatticeSystem.carrierEq_top_sub_eq
theorem lift_bot_eq_bot : lift (⊥ : (M.fn148 A B hBA h).Sub ι) = B.eqGt15 ι := LatticeSystem.carrierEq_bot_sub_eq
open Classical in
theorem lift_map_sub_eq_lift_map (t : Matrix ι' ι R) (S : (M.fn148 A B hBA h).Sub ι) : lift (S.map t : (M.fn148 A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.eqGt15 ι' := LatticeSystem.carrierEq_map_eq_carrierEq t S
open Classical in
theorem lift_pullback_sub_eq_lift_pullback (t : Matrix ι' ι R) (S : (M.fn148 A B hBA h).Sub ι') : lift (S.pullback t : (M.fn148 A B hBA h).Sub ι) =
    (lift S).pullback (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.eqGt15 ι := LatticeSystem.carrierEq_pullback_eq_carrierEq t S
theorem lift_eq_eqGt (X : M.toLatticeSystem.Sub (ι × κ)) : lift (eq52 hBA h X) = X ⊓ A.eqGt15 ι ⊔ B.eqGt15 ι := LatticeSystem.carrierEq_theoremSub_eq_eqGt X
theorem le275 {X Y : M.toLatticeSystem.Sub (ι × κ)} (l : X ≤ Y) : eq52 hBA h X ≤ eq52 hBA h Y := LatticeSystem.theoremSub_le_theoremSub l
theorem dimOf_eq_rel_lift (S : (M.fn148 A B hBA h).Sub ι) : FinSystem.dimOf S = (M.rel (lift S) (B.eqGt15 ι)).toReal := by
  rw [FinSystem.dimOf, rel_eq_rel_lift, lift_bot_eq_bot]
end LatticeSystemStrictFintypeSubRel

namespace FinSystem
variable {R : Type} [CommRing R] (M : FinSystem.{u} R)
structure FinAddOne where
  n : ℕ
  c : Fin (n + 1) → M.Sub Unit
  anti : Antitone c
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
variable {M}
theorem FinAddOne.piProd_fin_eq_gt (C : M.FinAddOne) : (LatticeSystem.Sub.piProd fun j : Fin C.n => C.c j.succ) ≤
    LatticeSystem.Sub.piProd fun j : Fin C.n => C.c j.castSucc := LatticeSystem.Sub.piProd_le_piProd fun j => C.anti j.castSucc_le_succ
def FinAddOne.eq53 (C : M.FinAddOne) : FinSystem.{u} R :=
  M.toLatticeSystemStrictFintypeSubRel.fn148 (LatticeSystem.Sub.piProd fun j : Fin C.n => C.c j.castSucc) (LatticeSystem.Sub.piProd fun j : Fin C.n => C.c j.succ) C.piProd_fin_eq_gt
    (rel_ne6 _ _)
private def FinAddOne.eqGt21 (C : M.FinAddOne) {ι : Type} [Fintype ι] (S : M.Sub ι) : M.Sub (ι × Unit × Fin C.n) :=
  NSActOnOne.fn170 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem FinAddOne.lift_relNe_eqGt_eq (C : M.FinAddOne) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    LatticeSystemStrictFintypeSubRel.lift (LatticeSystemStrictFintypeSubRel.eq52 C.piProd_fin_eq_gt (rel_ne6 _ _) (C.eqGt21 S)) = C.eqGt21 S := by
  refine NSActOnOne.carrierEq_theoremSub_eq ?_ ?_ <;> rw [← NSActOnOne.eq_gt_pow_eq_piProd_eqGt] <;> refine NSActOnOne.le260 fun j => ?_
  · exact le_sup_right
  · exact sup_le inf_le_right (LatticeSystem.Sub.pow_le_pow6 (C.anti j.castSucc_le_succ))
private theorem FinAddOne.rel_eqGt_piProd_fin (C : M.FinAddOne) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.eqGt21 S) ((LatticeSystem.Sub.piProd fun j : Fin C.n => C.c j.succ).eqGt15 ι)).toReal = dimOf S := by
  have fn256 := fun j : Fin C.n => NSActOnOne.rel_toReal_eq_dimOf_sub_dimOf S (LatticeSystem.Sub.pow_le_pow6 (ι := ι) (C.anti j.castSucc_le_succ))
  have h₁ := Fin.sum_univ_castSucc fun j => dimOf (S ⊓ (C.c j).pow ι)
  have h₂ := Fin.sum_univ_succ fun j => dimOf (S ⊓ (C.c j).pow ι)
  rw [C.last, LatticeSystem.Sub.bot_sub_unit_pow, inf_bot_eq, dimOf_bot_sub_eq] at h₁
  rw [C.first, LatticeSystem.Sub.pow_top_sub_unit_eq_top, inf_top_eq] at h₂
  rw [← NSActOnOne.eq_gt_pow_eq_piProd_eqGt, eqGt21, NSActOnOne.rel_eq_sum_rel, ENNReal.toReal_sum fun _ _ => rel_ne6 _ _]
  simp only [fn256, Finset.sum_sub_distrib]
  linarith
theorem FinAddOne.sub_eq_and_top (C : M.FinAddOne) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.eq53.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ LatticeSystem.carrierEqAbsExists _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ LatticeSystem.Sub.pow ι (C.c j.castSucc) ⊔ LatticeSystem.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => LatticeSystemStrictFintypeSubRel.eq52 C.piProd_fin_eq_gt (rel_ne6 _ _) (C.eqGt21 S), fun S T h => LatticeSystemStrictFintypeSubRel.le275 <|
    NSActOnOne.le260 fun j => sup_le_sup_right (inf_le_inf_right _ h) _⟩, fun S => ?_, ?_, fun S x => ?_⟩
  · exact (LatticeSystemStrictFintypeSubRel.dimOf_eq_rel_lift _).trans ((congrArg (fun X => (M.rel X _).toReal) (C.lift_relNe_eqGt_eq S)).trans (C.rel_eqGt_piProd_fin S))
  · refine LatticeSystemStrictFintypeSubRel.injective_lift ((C.lift_relNe_eqGt_eq ⊤).trans (Eq.trans ?_ LatticeSystemStrictFintypeSubRel.lift_top_eq_top.symm))
    rw [← NSActOnOne.eq_gt_pow_eq_piProd_eqGt]
    exact congrArg NSActOnOne.fn170 (funext fun j => by
      rw [top_inf_eq, sup_eq_left.2 (LatticeSystem.Sub.pow_le_pow6 (C.anti j.castSucc_le_succ))])
  · exact (congrArg (x ∈ ·.1) (C.lift_relNe_eqGt_eq S)).to_iff.trans NSActOnOne.mem_one_iff_eq_gt_mem_one3
def FinAddOne.defFinAddEq (C : M.FinAddOne) (ι : Type) [Fintype ι] : M.Sub ι →o C.eq53.Sub ι := (C.sub_eq_and_top ι).choose
def FinAddOne.fn239 (C : M.FinAddOne) (x : M.F) : C.eq53.F :=
  RFiltration.pushforward (C.defFinAddEq Unit) (C.sub_eq_and_top Unit).choose_spec.1 (C.sub_eq_and_top Unit).choose_spec.2.1 x
theorem FinAddOne.mem_lift_defFin_one (C : M.FinAddOne) {ι : Type} [Fintype ι] (S : M.Sub ι) (x : ι × Unit × Fin C.n → M.W) :
    x ∈ (LatticeSystemStrictFintypeSubRel.lift (C.defFinAddEq ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ LatticeSystem.Sub.pow ι (C.c j.castSucc) ⊔ LatticeSystem.Sub.pow ι (C.c j.succ)).1 := (C.sub_eq_and_top ι).choose_spec.2.2 S x
private theorem FinAddOne.lift_defFin_eq (C : M.FinAddOne) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    LatticeSystemStrictFintypeSubRel.lift (C.defFinAddEq ι S) = C.eqGt21 S := LatticeSystem.Sub.ext fun x => (C.mem_lift_defFin_one S x).trans NSActOnOne.mem_one_iff_eq_gt_mem_one3.symm
theorem FinAddOne.defFin_map_le_defFin_map (C : M.FinAddOne) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) :
    (C.defFinAddEq ι A).map t ≤ C.defFinAddEq κ (A.map t) := by
  refine LatticeSystemStrictFintypeSubRel.lift_le_lift_le.1 ((LatticeSystemStrictFintypeSubRel.lift_map_sub_eq_lift_map t _).trans_le (sup_le ?_ (NSActOnOne.eqGt_le_carrierEq _)))
  rw [C.lift_defFin_eq, C.lift_defFin_eq]
  exact (NSActOnOne.map_oneMul_unit_le t _).trans (NSActOnOne.le260 fun j => NSActOnOne.pow_map_le_map t A _ _)
theorem FinAddOne.defFin_pullback_le_defFin (C : M.FinAddOne) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ) :
    C.defFinAddEq ι (B.pullback t) ≤ (C.defFinAddEq κ B).pullback t :=
  LatticeSystem.Sub.map_le_iff_le_pullback.1 ((C.defFin_map_le_defFin_map t _).trans ((C.defFinAddEq κ).mono (LatticeSystem.Sub.pullback_map_le t B)))
theorem FinAddOne.defFin_oplus_eq_defFin (C : M.FinAddOne) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    C.defFinAddEq (ι ⊕ κ) (A.oplus B) = (C.defFinAddEq ι A).oplus (C.defFinAddEq κ B) := by
  refine LatticeSystemStrictFintypeSubRel.injective_lift (LatticeSystem.Sub.ext fun x => (C.mem_lift_defFin_one _ x).trans (Iff.trans ?_ NSActOnOne.mem_carrierEq_oplus_one.symm))
  refine Iff.trans ?_ (and_congr (C.mem_lift_defFin_one A _) (C.mem_lift_defFin_one B _)).symm
  simp only [NSActOnOne.oplus_eq_oplus3, LatticeSystem.Sub.mem_oplus_one_iff_eq_gt_inl, forall_and]
end FinSystem

namespace FinSystem
variable {R : Type} [CommRing R]
open MetricCone
structure FintypeSubImp (M N : FinSystem.{u} R) where
  eq53 : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  dimOfEqDimOf : ∀ ι [Fintype ι] (A : M.Sub ι), dimOf (eq53 ι A) = dimOf A
  top_eq : ∀ ι [Fintype ι], eq53 ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), (eq53 ι A).map t ≤ eq53 κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    eq53 ι (B.pullback t) ≤ (eq53 κ B).pullback t
  field86 : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    eq53 (ι ⊕ κ) (A.oplus B) = (eq53 ι A).oplus (eq53 κ B)
def FintypeSubImp.unit2 {M N : FinSystem.{u} R} (d : FintypeSubImp M N) (x : M.F) : N.F :=
  RFiltration.pushforward (d.eq53 Unit) (d.dimOfEqDimOf Unit) (d.top_eq Unit) x
structure OppositeInner_Eq {M N : FinSystem.{u} R} (d : FintypeSubImp M N) (V : M.F) (V' : N.F) : Prop where
  opposite2 : RFiltration.Opposite (d.unit2 V) V'
  pred5 : ∀ x, RFiltration.Pred64 (d.unit2 V) V' (d.unit2 x)
  inner__eq : ∀ x, inner_ (d.unit2 x) (d.unit2 V) = inner_ x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop (𝓝 (dist (d.unit2 x) (d.unit2 y)))
def FinAddOne.eq54 {M : FinSystem.{u} R} (C : M.FinAddOne) : FintypeSubImp M C.eq53 where
  eq53 ι _ := C.defFinAddEq ι
  dimOfEqDimOf ι _ := (C.sub_eq_and_top ι).choose_spec.1
  top_eq ι _ := (C.sub_eq_and_top ι).choose_spec.2.1
  map_le := C.defFin_map_le_defFin_map
  le_comap := C.defFin_pullback_le_defFin
  field86 := C.defFin_oplus_eq_defFin
theorem FinAddOne.unit_eq_unit6 {M : FinSystem.{u} R} (C : M.FinAddOne) (x : M.F) : C.eq54.unit2 x = C.fn239 x := rfl
def FintypeSubImp.comp {M N P : FinSystem.{u} R} (e : FintypeSubImp N P) (d : FintypeSubImp M N) : FintypeSubImp M P where
  eq53 ι _ := (e.eq53 ι).comp (d.eq53 ι)
  dimOfEqDimOf ι _ A := (e.dimOfEqDimOf ι _).trans (d.dimOfEqDimOf ι A)
  top_eq ι _ := by simp [d.top_eq, e.top_eq]
  map_le t A := (e.map_le t _).trans ((e.eq53 _).mono (d.map_le t A))
  le_comap t B := ((e.eq53 _).mono (d.le_comap t B)).trans (e.le_comap t _)
  field86 A B := by simp [d.field86, e.field86]
theorem FintypeSubImp.comp_unit_eq_unit {M N P : FinSystem.{u} R} (e : FintypeSubImp N P) (d : FintypeSubImp M N) (x : M.F) :
    (e.comp d).unit2 x = e.unit2 (d.unit2 x) := rfl
def FintypeSubImp.FintypeSubAppEqApp {M N : FinSystem.{u} R} (d : FintypeSubImp M N) {G : Type} [Group G] (a : SysAction G M) (b : SysAction G N) : Prop :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.eq53 ι ((a.hom g).app ι A) = (b.hom g).app ι (d.eq53 ι A)

def theoremFintypeImp (M : FinSystem.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : FinSystem.{u} R := M.toLatticeSystemStrictFintypeSubRel.fn148 a b h (rel_ne6 _ _)
theorem fintypeSub_piProd_eq_gt_tov747052_eq_gt {J : Type} [Fintype J] (M : J → FinSystem.{u} R) : FintypeSubLe (LatticeSystem.piProd fun j => (M j).toLatticeSystem)
    fun A B => ∑ j, (M j).rel (LatticeSystem.omitFintypeTheorem A j) (LatticeSystem.omitFintypeTheorem B j) := NSActOnOne.fintypeSub_piProd_eq_gt_tov747052_eq_gt M
theorem strictFintype_ofData_piProd_eq_gt_tov747052_eq {J : Type} [Fintype J] (M : J → FinSystem.{u} R) : StrictFintypeSub (LatticeSystemRelFintypeSubImp.ofData (LatticeSystem.piProd fun j => (M j).toLatticeSystem)
    (fun A B => ∑ j, (M j).rel (LatticeSystem.omitFintypeTheorem A j) (LatticeSystem.omitFintypeTheorem B j)) (fintypeSub_piProd_eq_gt_tov747052_eq_gt M)) := NSActOnOne.strictFintype_ofData_piProd_eq_gt_tov747052_eq M _
def piProd {J : Type} [Fintype J] (M : J → FinSystem.{u} R) : FinSystem.{u} R := FinSystem.ofData (LatticeSystemRelFintypeSubImp.ofData (LatticeSystem.piProd fun j => (M j).toLatticeSystem)
    (fun A B => ∑ j, (M j).rel (LatticeSystem.omitFintypeTheorem A j) (LatticeSystem.omitFintypeTheorem B j)) (fintypeSub_piProd_eq_gt_tov747052_eq_gt M)) (strictFintype_ofData_piProd_eq_gt_tov747052_eq M)
def eqPullbackSelMat {M : FinSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.theoremFintypeImp b a h).Sub ι where
  toFun S := LatticeSystemStrictFintypeSubRel.eq52 h (rel_ne6 _ _) (S.pullback (selMat R fun i => (i, ())))
  monotone' _ _ l := LatticeSystemStrictFintypeSubRel.le275 (LatticeSystem.Sub.aux293 _ l)
private theorem lift_eqPullback_eq_pow {M : FinSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    LatticeSystemStrictFintypeSubRel.lift (eqPullbackSelMat h ι S) = NSActOnOne.up ι (S ⊓ a.pow ι ⊔ b.pow ι) := NSActOnOne.carrierEq_theoremSub_eq_pow h S
theorem dimOf_eqPullback_eq_dimOf {M : FinSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    dimOf (eqPullbackSelMat h ι S) = dimOf (S ⊓ a.pow ι) - dimOf (S ⊓ b.pow ι) := by
  refine (LatticeSystemStrictFintypeSubRel.dimOf_eq_rel_lift _).trans ?_
  rw [lift_eqPullback_eq_pow, ← NSActOnOne.pow_eq_eqGt, NSActOnOne.rel_eq_rel7, NSActOnOne.rel_toReal_eq_dimOf_sub_dimOf S (LatticeSystem.Sub.pow_le_pow6 h)]
theorem eqPullback_unit_sub_eqPullback {M : FinSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (eqPullbackSelMat h Unit S) - val (eqPullbackSelMat h Unit T) ≤ 1 * (val S - val T) := by
  have h₁ := ModularVal.rel_le_rel2 S T (a.pow Unit)
  have h₂ : dimOf (T ⊓ b.pow Unit) ≤ dimOf (S ⊓ b.pow Unit) := dimOf_le_dimOf2 (inf_le_inf_right _ l)
  rw [ModularVal.rel, ModularVal.rel, inf_eq_right.2 l, inf_eq_right.2 (inf_le_inf_right _ l)] at h₁
  simp only [eq_dimOf, dimOf_eqPullback_eq_dimOf] at h₁ ⊢
  linarith
theorem eqPullback_top_eq_top {M : FinSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    eqPullbackSelMat h ι ⊤ = ⊤ := by
  refine LatticeSystemStrictFintypeSubRel.injective_lift ((lift_eqPullback_eq_pow h ⊤).trans (Eq.trans ?_ LatticeSystemStrictFintypeSubRel.lift_top_eq_top.symm))
  rw [top_inf_eq, sup_eq_left.2 (LatticeSystem.Sub.pow_le_pow6 h), NSActOnOne.pow_eq_eqGt]
theorem eqPullback_bot_eq_bot {M : FinSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    eqPullbackSelMat h ι ⊥ = ⊥ := by
  refine LatticeSystemStrictFintypeSubRel.injective_lift ((lift_eqPullback_eq_pow h ⊥).trans (Eq.trans ?_ LatticeSystemStrictFintypeSubRel.lift_bot_eq_bot.symm))
  rw [bot_inf_eq, bot_sup_eq, NSActOnOne.pow_eq_eqGt]
def ofDataUnitOne {M : FinSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.theoremFintypeImp b a h).F :=
  RFiltration.ofDataEqGtStepTheorem (eqPullbackSelMat h Unit) 1 (eqPullback_unit_sub_eqPullback h) (eqPullback_top_eq_top h Unit) (eqPullback_bot_eq_bot h Unit) x
end FinSystem

end CoreLib
