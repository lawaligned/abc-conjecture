module

public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open scoped ENNReal
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem.Sub
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pow_le_pow9 {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V :=
  fun _ hx => mem_one_iff_eq_gt_mem.2 fun i => h (mem_one_iff_eq_gt_mem.1 hx i)

theorem pow_eq_pow_oplus_pow (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).oplus (pow κ U) :=
  eq213 fun x => by simp only [mem_one_iff_eq_gt_mem, mem_oplus_one_iff_eq_gt_inl, Sum.forall]

theorem pow_pullback_eq_pow [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (U : M.Sub Unit) :
    (pow κ U).pullback t = pow ι U := by
  refine le_antisymm (fun x hx => ?_) (map_le_iff_le.1 (pow_map_le_pow t U))
  rw [← actOn_one_matrix_eq2 (R := R) x, ← h, actOn_mul_eq_actOn2]
  exact pow_map_le_pow s U ⟨_, hx, rfl⟩
end LatticeSystem.Sub

namespace LatticeSystemRelFintypeSubImp
variable {R : Type} [CommRing R] (M : LatticeSystemRelFintypeSubImp.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open LatticeSystem LatticeSystem.Sub

theorem rel_pow_eq_rel (e : ι ≃ κ) (U V : M.toLatticeSystem.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h₁ : eqOneZeroTheoremCommRing R e.symm * (eqOneZeroTheoremCommRing R e.symm).transpose = 1 := eqOne_mul_eqOne_transpose e.symm.injective
  have h₂ : (eqOneZeroTheoremCommRing R e.symm).transpose * eqOneZeroTheoremCommRing R e.symm = 1 := (Matrix.mul_eq_one_comm_of_equiv e.symm).1 h₁
  rw [← pow_map_eq_pow2 h₁ U, ← pow_map_eq_pow2 h₁ V, M.rel_map_eq_rel3 h₂]

theorem rel_pow_eq_card (ι : Type) [Fintype ι] (U V : M.toLatticeSystem.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [M.rel_pow_eq_rel e, ih, Fintype.card_congr e]
  · rw [M.rel2 (eq250 _ _).le]; simp
  · intro α _ ih
    rw [M.rel_pow_eq_rel (Equiv.optionEquivSumPUnit.{0} α).symm, pow_eq_pow_oplus_pow, pow_eq_pow_oplus_pow, M.rel_oplus_eq_rel, ih, pow_unit_eq2,
      pow_unit_eq2, Fintype.card_option, Nat.cast_succ, add_mul, one_mul]

theorem rel_eq_rel6 {A C : M.toLatticeSystem.Sub ι} (h : A ≤ C) (B : M.toLatticeSystem.Sub ι) : M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.rel_eq_rel8, sup_right_comm, sup_eq_right.2 h, M.rel_eq_rel11]

theorem rel_add_rel_le_rel_add_rel (A B N : M.toLatticeSystem.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have h₁ : M.rel (A ⊔ B) N ≤ M.rel B (A ⊔ N) + M.rel A N := by
    have := M.rel_le_rel_add_rel (A ⊔ B) (A ⊔ N) N
    rwa [M.rel_eq_rel6 le_sup_left, M.rel_eq_rel8] at this
  have h₂ : M.rel B (A ⊔ N) + M.rel (A ⊓ B) N ≤ M.rel B N := by
    rw [← M.fintypeSubRelEqRel B N, M.rel_add (le_sup_right : B ⊓ N ≤ A ⊓ B ⊔ B ⊓ N) (sup_le inf_le_right inf_le_left),
      M.rel_eq_rel8]
    exact add_le_add (M.rel_le_rel3 _ (sup_le_sup inf_le_left inf_le_right)) (M.rel_le_rel3 _ inf_le_right)
  calc _ ≤ M.rel B (A ⊔ N) + M.rel A N + M.rel (A ⊓ B) N := add_le_add h₁ le_rfl
    _ = M.rel A N + (M.rel B (A ⊔ N) + M.rel (A ⊓ B) N) := by ring
    _ ≤ _ := add_le_add le_rfl h₂

theorem rel_map_add_rel (t : Matrix κ ι R) (A : M.toLatticeSystem.Sub ι) {N : M.toLatticeSystem.Sub ι} {N' : M.toLatticeSystem.Sub κ}
    (h : N.map t ≤ N') : M.rel (A.map t) N' + M.rel (A ⊓ pullback t ⊥) N ≤ M.rel A N := by
  rw [← M.fintypeSubRelEqRel A N, M.rel_eq_rel_map t (inf_le_left : A ⊓ N ≤ A)]
  exact add_le_add (M.rel_le_rel3 _ ((map_le_map2 t inf_le_right).trans h)) (M.rel_le_rel3 _ inf_le_right)
end LatticeSystemRelFintypeSubImp

end CoreLib
