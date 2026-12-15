module

public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

theorem eq_gt_actOn_blockDiagonal_eq_gt_eq {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => actOn W (Matrix.blockDiagonal t) x (k, j)) = actOn W (t j) fun i => x (i, j) := by
  funext k
  simp [actOn_eq_sum_smul, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

namespace LatticeSystem.Sub
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem piProd_map_blockDiagonal_eq [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (piProd A).map (Matrix.blockDiagonal t) = piProd fun j => (A j).map (t j) := by
  refine eq213 fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_piProd_one_iff_eq_gt.2 fun j => ⟨_, mem_piProd_one_iff_eq_gt.1 hx j, (eq_gt_actOn_blockDiagonal_eq_gt_eq t x j).symm⟩
  · choose x hx e using mem_piProd_one_iff_eq_gt.1 hy
    refine ⟨fun p => x p.2 p.1, mem_piProd_one_iff_eq_gt.2 hx, funext fun p => ?_⟩
    exact (congrFun (eq_gt_actOn_blockDiagonal_eq_gt_eq t _ p.2) p.1).trans (congrFun (e p.2) p.1)

theorem piProd_pullback_blockDiagonal_eq [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (piProd B).pullback (Matrix.blockDiagonal t) = piProd fun j => (B j).pullback (t j) :=
  eq213 fun x => by simp only [mem_pullback_one_iff_actOn_mem_one, mem_piProd_one_iff_eq_gt, eq_gt_actOn_blockDiagonal_eq_gt_eq]

omit [Fintype κ] in
theorem eq_gt_mem_one3 {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1) (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => actOn M.W t x k) ∈ V.1 := by
  have : (fun _ : Unit => actOn M.W t x k) = ∑ i, actOn M.W (t k i • (1 : Matrix Unit Unit R)) fun _ => x i := by
    funext; simp [actOn_eq_sum_smul]
  rw [this]
  exact V.1.sum_mem fun i _ => h i ⟨_, hx i, rfl⟩

end LatticeSystem.Sub

namespace LatticeSystemRelFintypeSubImp
variable {R : Type} [CommRing R] (M : LatticeSystemRelFintypeSubImp.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open LatticeSystem LatticeSystem.Sub

theorem sum_rel_le_rel (U : M.toLatticeSystem.Sub Unit) (V : J → M.toLatticeSystem.Sub Unit) {X : M.toLatticeSystem.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) : ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  rw [← M.rel_piProd_eq_sum_rel fun _ => U]
  refine le_trans ?_ (M.rel_le_rel6 (eqOneZeroTheoremCommRing R (Prod.snd : Unit × J → J)) _ _)
  refine (M.rel_le_rel7 (fun y hy => ?_) _).trans (M.rel_le_rel3 _ ?_)
  · exact ⟨fun j => y ((), j), mem_one_iff_eq_gt_mem.2 (mem_piProd_one_iff_eq_gt.1 hy), actOn_eqOne_eq_gt _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [actOn_eqOne_eq_gt]
    exact mem_piProd_one_iff_eq_gt.2 (h x hx)
end LatticeSystemRelFintypeSubImp

end CoreLib
