module

public import Arithmetic.CoreLib.FinSystem.Isometry
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSActOnOne
universe u
open LatticeSystem LatticeSystem.Sub
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev oneMulKroneckerMap (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem actOn_oneMul_eq_gt_actOn_eq_gt (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    actOn M.W (oneMulKroneckerMap κ t) x = fun p => actOn M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [actOn_eq_sum_smul, Fintype.sum_prod_type, Matrix.one_apply]

theorem piProd_eq_gt_map (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.piProd Y).map (oneMulKroneckerMap J t) = Sub.piProd fun j => (Y j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_piProd_one_iff_eq_gt.2 fun j => ⟨_, mem_piProd_one_iff_eq_gt.1 hx j, by rw [actOn_oneMul_eq_gt_actOn_eq_gt]⟩
  · choose x hx e using fun j => mem_map_one_iff_exists_mem_one.1 (mem_piProd_one_iff_eq_gt.1 hy j)
    refine ⟨fun p => x p.2 p.1, mem_piProd_one_iff_eq_gt.2 hx, ?_⟩
    rw [actOn_oneMul_eq_gt_actOn_eq_gt]
    exact funext fun p => congrFun (e p.2) p.1

theorem piProd_pullback_oneMul_eq (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.piProd Y).pullback (oneMulKroneckerMap J t) = Sub.piProd fun j => (Y j).pullback t :=
  Sub.ext fun x => by simp only [mem_pullback_one_iff_actOn_mem_one, mem_piProd_one_iff_eq_gt, actOn_oneMul_eq_gt_actOn_eq_gt]

theorem eqGt_le_eqGt6 {A B : M.Sub κ} (h : B ≤ A) : B.eqGt15 ι ≤ A.eqGt15 ι :=
  fun _ hx => mem_eqGt_one_iff_eq_gt.2 fun i => h (mem_eqGt_one_iff_eq_gt.1 hx i)

theorem pow_eq_pow_oplus_pow (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).oplus (U.pow κ) :=
  Sub.ext fun x => by simp only [mem_one_iff_eq_gt_mem, mem_oplus_one_iff_eq_gt_inl, Sum.forall]

omit [Fintype ι] in
theorem selMat_mul_selMat_symm [DecidableEq ι] (e : ι ≃ κ) : selMat R e * selMat R e.symm = 1 := by
  rw [selMat_mul_selMat_eq, e.symm_comp_self, selMat_imp_eq_one]

theorem pullback_selMat_eq_map (e : ι ≃ κ) (A : M.Sub ι) : A.pullback (selMat R e) = A.map (selMat R e.symm) := by
  classical
  exact (map_eq_pullback (selMat_mul_selMat_symm e.symm) (selMat_mul_selMat_symm e) A).symm

theorem pullback_selMat_pullback_selMat (e : ι ≃ κ) (A : M.Sub ι) : (A.pullback (selMat R e)).pullback (selMat R e.symm) = A := by
  classical rw [pullback_eq_pullback_mul, selMat_mul_selMat_symm, pullback_one_matrix_eq]

theorem pullback_selMat_le_pullback (e : ι ≃ κ) {A B : M.Sub ι} : A.pullback (selMat R e) ≤ B.pullback (selMat R e) ↔ A ≤ B :=
  ⟨fun h => by simpa only [pullback_selMat_pullback_selMat] using aux293 (selMat R e.symm) h, aux293 _⟩

def eq_gt_eq_gt2 (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.pullback (selMat R e)
  invFun B := B.pullback (selMat R e.symm)
  left_inv := pullback_selMat_pullback_selMat e
  right_inv := pullback_selMat_pullback_selMat e.symm
  map_rel_iff' := pullback_selMat_le_pullback e

theorem mem_eqGt_one_iff {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (eq_gt_eq_gt2 e A).1 ↔ (fun i => x (e i)) ∈ A.1 := mem_pullback_selMat_one
theorem mem_eqGt_symm_one {e : ι ≃ κ} {A : M.Sub κ} {x} : x ∈ ((eq_gt_eq_gt2 e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  mem_pullback_selMat_one

theorem rel_eqGt_eq_rel (N : LatticeSystemRelFintypeSubImp.{u} R) (e : ι ≃ κ) (A B : N.toLatticeSystem.Sub ι) : N.rel (eq_gt_eq_gt2 e A) (eq_gt_eq_gt2 e B) = N.rel A B := by
  classical
  change N.rel (A.pullback (selMat R e)) (B.pullback (selMat R e)) = _
  rw [pullback_selMat_eq_map, pullback_selMat_eq_map, N.rel_map_eq_rel3 (selMat_mul_selMat_symm e)]

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := eq_gt_eq_gt2 (Equiv.prodPUnit ι).symm
theorem mem_one_iff_eq3 {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := mem_eqGt_one_iff
theorem eq_piProd_unit_eq (A : M.Sub ι) : up ι A = Sub.piProd fun _ : Unit => A :=
  Sub.ext fun _ => mem_one_iff_eq3.trans ⟨fun h => mem_piProd_one_iff_eq_gt.2 fun _ => h, fun h => mem_piProd_one_iff_eq_gt.1 h ()⟩
theorem pow_eq_eqGt (U : M.Sub Unit) : up ι (U.pow ι) = U.eqGt15 ι :=
  Sub.ext fun _ => mem_one_iff_eq3.trans (mem_one_iff_eq_gt_mem.trans mem_eqGt_one_iff_eq_gt.symm)
theorem map_eq_map_oneMul (t : Matrix ι' ι R) (A : M.Sub ι) : up ι' (A.map t) = (up ι A).map (oneMulKroneckerMap Unit t) := by
  rw [eq_piProd_unit_eq, eq_piProd_unit_eq, piProd_eq_gt_map]
theorem pullback_eq_pullback_oneMul (t : Matrix ι' ι R) (A : M.Sub ι') : up ι (A.pullback t) = (up ι' A).pullback (oneMulKroneckerMap Unit t) := by
  rw [eq_piProd_unit_eq, eq_piProd_unit_eq, piProd_pullback_oneMul_eq]
theorem rel_eq_rel7 (N : LatticeSystemRelFintypeSubImp.{u} R) (A B : N.toLatticeSystem.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B := rel_eqGt_eq_rel N _ A B

def fn170 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := eq_gt_eq_gt2 ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.piProd Y)
theorem mem_one_iff_eq_gt_mem_one3 {Y : J → M.Sub ι} {x} : x ∈ (fn170 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 := mem_eqGt_one_iff.trans mem_piProd_one_iff_eq_gt
theorem le260 {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : fn170 Y ≤ fn170 Z := (eq_gt_eq_gt2 _).monotone (piProd_le_piProd h)
theorem eq_gt_pow_eq_piProd_eqGt (U : J → M.Sub Unit) : (fn170 fun j => (U j).pow ι) = (Sub.piProd U).eqGt15 ι :=
  Sub.ext fun x => by
    simp only [mem_one_iff_eq_gt_mem_one3, mem_one_iff_eq_gt_mem, mem_eqGt_one_iff_eq_gt, mem_piProd_one_iff_eq_gt]
    exact forall_comm
theorem rel_eq_sum_rel (N : LatticeSystemRelFintypeSubImp.{u} R) (Y Z : J → N.toLatticeSystem.Sub ι) : N.rel (fn170 Y) (fn170 Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [fn170, fn170, rel_eqGt_eq_rel, N.rel_piProd_eq_sum_rel]
theorem map_oneMul_unit_le (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (fn170 Y).map (oneMulKroneckerMap (Unit × J) t) ≤ fn170 fun j => (Y j).map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_one_iff_eq_gt_mem_one3.2 fun j => ⟨_, mem_one_iff_eq_gt_mem_one3.1 hx j, by rw [actOn_oneMul_eq_gt_actOn_eq_gt]⟩

theorem pow_map_le_map (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.map3]
  exact sup_le_sup ((map_le_map t _ _).trans (inf_le_inf_left _ (pow_map_le_pow t a))) (pow_map_le_pow t b)

theorem oplus_eq_oplus3 (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.oplus T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).oplus (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [pow_eq_pow_oplus_pow, pow_eq_pow_oplus_pow, oplus_eq_oplus2, oplus_eq_oplus]

theorem rel_toReal_eq_dimOf_sub_dimOf {N : FinSystem.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = FinSystem.dimOf (S ⊓ a) - FinSystem.dimOf (S ⊓ b) := by
  rw [N.rel_eq_rel8, ← N.fintypeSubRelEqRel, FinSystem.rel_toReal_eq_dimOf inf_le_left, inf_assoc, inf_eq_right.2 h]

section ImpImp2
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem carrierEq_le_eqGt (S : (LatticeSystem.fn148 A B hBA).Sub ι) : carrierEqOneDef S ≤ A.eqGt15 ι := by
  rw [← carrierEq_top_sub_eq (hBA := hBA)]; exact carrierEq_le_carrierEq_iff3.2 le_top
theorem eqGt_le_carrierEq (S : (LatticeSystem.fn148 A B hBA).Sub ι) : B.eqGt15 ι ≤ carrierEqOneDef S := by
  rw [← carrierEq_bot_sub_eq (hBA := hBA)]; exact carrierEq_le_carrierEq_iff3.2 bot_le
theorem carrierEq_theoremSub_eq {X : M.Sub (ι × κ)} (h₁ : B.eqGt15 ι ≤ X) (h₂ : X ≤ A.eqGt15 ι) :
    carrierEqOneDef (theoremSubCarrierEq hBA X) = X := by rw [carrierEq_theoremSub_eq_eqGt, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem mem_carrierEq_oplus_one {S : (LatticeSystem.fn148 A B hBA).Sub ι} {T : (LatticeSystem.fn148 A B hBA).Sub ι'} {x} :
    x ∈ (carrierEqOneDef (S.oplus T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (carrierEqOneDef S).1 ∧ (fun p => x (.inr p.1, p.2)) ∈ (carrierEqOneDef T).1 :=
  ⟨fun ⟨h, l, r⟩ => ⟨⟨fun i => h (.inl i), l⟩, fun i => h (.inr i), r⟩,
    fun ⟨⟨h, l⟩, h', r⟩ => ⟨Sum.rec h h', l, r⟩⟩
end ImpImp2

theorem carrierEq_theoremSub_eq_pow {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    carrierEqOneDef (theoremSubCarrierEq h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [carrierEq_theoremSub_eq_eqGt, OrderIso.map_sup, OrderIso.map_inf, pow_eq_eqGt, pow_eq_eqGt]

end CoreLib.NSActOnOne
