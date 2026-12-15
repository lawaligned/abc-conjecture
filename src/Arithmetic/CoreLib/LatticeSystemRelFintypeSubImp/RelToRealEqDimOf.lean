module

public import Arithmetic.CoreLib.FinSystem.EqDimOf
public import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing

@[expose] public section

open scoped ENNReal
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystemRelFintypeSubImp
variable {R : Type} [CommRing R] (M : LatticeSystemRelFintypeSubImp.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open LatticeSystem LatticeSystem.Sub

theorem rel_eq_zero2 (A : M.toLatticeSystem.Sub ι) : M.rel A A = 0 := M.rel2 le_rfl
theorem rel_eq_rel8 (A B : M.toLatticeSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.map_one_matrix_eq, pullback_one_matrix_eq] using M.rel_map 1 A B
theorem rel_eq_rel11 (A B : M.toLatticeSystem.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by rw [sup_comm, rel_eq_rel8]
theorem rel_eq_rel9 {A B B' : M.toLatticeSystem.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.fintypeSubRelEqRel, h, M.fintypeSubRelEqRel]
theorem rel_le_rel7 {A A' : M.toLatticeSystem.Sub ι} (h : A ≤ A') (B : M.toLatticeSystem.Sub ι) : M.rel A B ≤ M.rel A' B := by
  simpa [M.rel2 h] using M.rel_le_rel_add_rel A A' B
theorem rel_le_rel3 (A : M.toLatticeSystem.Sub ι) {B B' : M.toLatticeSystem.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  simpa [M.rel2 h] using M.rel_le_rel_add_rel A B B'
theorem rel_map_eq_rel_pullback (t : Matrix κ ι R) (A : M.toLatticeSystem.Sub ι) (B : M.toLatticeSystem.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.pullback t) := by rw [← M.rel_map, rel_eq_rel8]
theorem rel_map_eq_rel4 (t : Matrix κ ι R) (A B : M.toLatticeSystem.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ pullback t ⊥) := by rw [rel_map_eq_rel_pullback, map_pullback_eq2]
theorem rel_map_eq_rel_pullback_bot (t : Matrix κ ι R) {A B : M.toLatticeSystem.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ pullback t ⊥) := by
  rw [rel_map_eq_rel4, ← M.fintypeSubRelEqRel, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm A]
theorem rel_eq_rel_map (t : Matrix κ ι R) {A B : M.toLatticeSystem.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ pullback t ⊥) B := by
  rw [M.rel_map_eq_rel_pullback_bot t h, M.rel_add (le_sup_left : B ≤ B ⊔ A ⊓ pullback t ⊥) (sup_le h inf_le_left),
    rel_eq_rel11]
theorem rel_map_eq_rel2 (t : Matrix κ ι R) {A B : M.toLatticeSystem.Sub ι} (h : (A ⊔ B) ⊓ pullback t ⊥ = ⊥) :
    M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [← rel_eq_rel8, ← Sub.map3, M.rel_map_eq_rel_pullback_bot t le_sup_right, h, sup_bot_eq, rel_eq_rel8]
theorem rel_map_eq_rel3 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toLatticeSystem.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B :=
  M.rel_map_eq_rel2 t (by rw [pullback_bot_sub_eq2 h, inf_bot_eq])
theorem rel_oplus_eq_rel (A B : M.toLatticeSystem.Sub ι) (A' B' : M.toLatticeSystem.Sub κ) :
    M.rel (A.oplus A') (B.oplus B') = M.rel A B + M.rel A' B' := by
  have hl : ∀ (X : M.toLatticeSystem.Sub ι) (X' : M.toLatticeSystem.Sub κ), (X.oplus X').map (eqOneZeroTheoremCommRing R Sum.inl) = X := fun X X' =>
    eq213 fun y => by
      simp only [mem_map_one_iff_exists_mem_one, mem_oplus_one_iff_eq_gt_inl, actOn_eqOne_eq_gt]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, X'.1.zero_mem⟩, rfl⟩⟩
  have hr : ∀ (X : M.toLatticeSystem.Sub ι) (X' : M.toLatticeSystem.Sub κ), (X.oplus X').map (eqOneZeroTheoremCommRing R Sum.inr) = X' := fun X X' =>
    eq213 fun y => by
      simp only [mem_map_one_iff_exists_mem_one, mem_oplus_one_iff_eq_gt_inl, actOn_eqOne_eq_gt]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.oplus A') ((A ⊓ B).oplus A') = M.rel A B := by
    rw [← hl A A', rel_map_eq_rel_pullback, hl]
    refine M.rel_eq_rel9 (eq213 fun x => ?_)
    simp only [mem_one_iff_mem_one_and_mem, mem_oplus_one_iff_eq_gt_inl, mem_pullback_one_iff_actOn_mem_one, actOn_eqOne_eq_gt]
    tauto
  have h₂ : M.rel ((A ⊓ B).oplus A') ((A ⊓ B).oplus (A' ⊓ B')) = M.rel A' B' := by
    rw [← hr (A ⊓ B) A', rel_map_eq_rel_pullback, hr]
    refine M.rel_eq_rel9 (eq213 fun x => ?_)
    simp only [mem_one_iff_mem_one_and_mem, mem_oplus_one_iff_eq_gt_inl, mem_pullback_one_iff_actOn_mem_one, actOn_eqOne_eq_gt]
    tauto
  rw [← M.fintypeSubRelEqRel, oplus_eq_oplus2, M.rel_add (oplus_le_oplus le_rfl inf_le_left) (oplus_le_oplus inf_le_left le_rfl), h₁, h₂]
end LatticeSystemRelFintypeSubImp

namespace FinSystem
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem zero_le_dimOf (A : M.Sub ι) : 0 ≤ dimOf A := ENNReal.toReal_nonneg
theorem dimOf_le_dimOf2 {A B : M.Sub ι} (h : A ≤ B) : dimOf A ≤ dimOf B := strictMono_dimOf_sub_imp.monotone h
theorem eq282 {A B : M.Sub ι} (h : A ≤ B) (h' : dimOf B ≤ dimOf A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (strictMono_dimOf_sub_imp hlt).not_ge h'
theorem rel_toReal_eq_dimOf {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = dimOf A - dimOf B := by
  rw [dimOf, M.rel_add (bot_le : ⊥ ≤ B) h, ENNReal.toReal_add (rel_ne6 _ _) (rel_ne6 _ _), dimOf,
    add_sub_cancel_right]
theorem spread_eq_sub {A B : M.Sub ι} (h : B ≤ A) : ModularVal.spread A B = dimOf A - dimOf B := by
  rw [ModularVal.spread, sup_eq_left.2 h, inf_eq_right.2 h, eq_dimOf, eq_dimOf]
theorem spread_map_sub_map_add_spread_pullback (t : Matrix κ ι R) (A B : M.Sub ι) :
    ModularVal.spread (A.map t : M.Sub κ) (B.map t) + ModularVal.spread (A ⊓ LatticeSystem.Sub.pullback t ⊥) (B ⊓ LatticeSystem.Sub.pullback t ⊥) ≤
      ModularVal.spread A B := by
  simp only [ModularVal.spread, eq_dimOf]
  have h₁ := dimOf_eq_dimOf_map t (A ⊔ B)
  have h₂ := dimOf_eq_dimOf_map t (A ⊓ B)
  have h₃ := dimOf_le_dimOf2 (M := M) (LatticeSystem.Sub.map_le_map t A B)
  have h₄ : dimOf (A ⊓ LatticeSystem.Sub.pullback t ⊥ ⊔ B ⊓ LatticeSystem.Sub.pullback t ⊥) ≤ dimOf ((A ⊔ B) ⊓ LatticeSystem.Sub.pullback t ⊥) :=
    dimOf_le_dimOf2 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [LatticeSystem.Sub.map3] at h₁
  rw [← inf_inf_distrib_right]
  linarith
end FinSystem

end CoreLib
