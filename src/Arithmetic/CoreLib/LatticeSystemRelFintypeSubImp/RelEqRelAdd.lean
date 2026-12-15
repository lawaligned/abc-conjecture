module

public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open scoped ENNReal
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystemRelFintypeSubImp
variable {R : Type} [CommRing R] (M : LatticeSystemRelFintypeSubImp.{u} R) {ι : Type} [Fintype ι] {A B a b : M.toLatticeSystem.Sub ι}

theorem rel_eq_rel_add (h : a ≤ A) (B : M.toLatticeSystem.Sub ι) :
    M.rel A a = M.rel (A ⊔ B) (a ⊔ B) + M.rel (A ⊓ B) (a ⊓ B) := by
  have h₁ : M.rel A (a ⊔ A ⊓ B) = M.rel (A ⊔ B) (a ⊔ B) := by
    rw [inf_comm, ← sup_inf_assoc_of_le B h, inf_comm, M.fintypeSubRelEqRel, ← M.rel_eq_rel8, ← sup_assoc, sup_eq_left.2 h]
  have h₂ : M.rel (a ⊔ A ⊓ B) a = M.rel (A ⊓ B) (a ⊓ B) := by
    rw [M.rel_eq_rel11]
    exact M.rel_eq_rel9 (by rw [← inf_assoc, inf_right_comm _ a B, inf_assoc A B B, inf_idem])
  rw [M.rel_add le_sup_left (sup_le h inf_le_left), h₁, h₂]

theorem rel_add_rel_eq_rel_add_rel (h : a ≤ A) (h' : b ≤ B) :
    M.rel A a + M.rel B b = M.rel (A ⊔ B) (a ⊔ b) + M.rel (A ⊓ B) (a ⊓ b) := by
  rw [M.rel_eq_rel_add h B, M.rel_eq_rel_add h' a, sup_comm B, sup_comm b, inf_comm B, inf_comm b,
    M.rel_add (sup_le_sup_left h' a) (sup_le_sup_right h B), M.rel_add (inf_le_inf_left a h') (inf_le_inf_right B h),
    add_add_add_comm]
end LatticeSystemRelFintypeSubImp

end CoreLib
