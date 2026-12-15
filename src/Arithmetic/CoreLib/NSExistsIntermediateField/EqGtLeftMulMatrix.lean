module

public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace CoreLib.NSExistsIntermediateField
open LatticeSystem LatticeSystem.Sub FinSystem
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem eq_gt_actOn_blockDiagonal_eq_gt_eq {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J] (t : Matrix κ ι R)
    (x : ι × J → W) (j : J) :
    (fun k => actOn W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) = actOn W t fun i => x (i, j) := by
  funext k
  simp [actOn_eq_sum_smul, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem piProd_map_blockDiagonal_eq_gt_eq_piProd {M : LatticeSystem.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.piProd A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.piProd fun j => (A j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_piProd_one_iff_eq_gt.2 fun j => ⟨_, mem_piProd_one_iff_eq_gt.1 hx j, (eq_gt_actOn_blockDiagonal_eq_gt_eq t x j).symm⟩
  · choose x hx e using fun j => mem_map_one_iff_exists_mem_one.1 (mem_piProd_one_iff_eq_gt.1 hy j)
    exact ⟨fun p => x p.2 p.1, mem_piProd_one_iff_eq_gt.2 hx, funext fun p =>
      (congrFun (eq_gt_actOn_blockDiagonal_eq_gt_eq t (fun p => x p.2 p.1) p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem piProd_eq_gt_map_one_matrix_tensor {M : LatticeSystem.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.piProd fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.piProd fun _ : J' => A := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_piProd_one_iff_eq_gt.2 fun j' => ?_
  have e : (fun i => actOn M.W ((1 : Matrix ι ι R) ⊗ₖ P) x (i, j')) = ∑ j, P j' j • fun i => x (i, j) := by
    funext i
    simp [actOn_eq_sum_smul, Fintype.sum_prod_type, Matrix.one_apply]
  rw [e]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (mem_piProd_one_iff_eq_gt.1 hx j)

theorem piProd_eq_gt_map {M : LatticeSystem.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R} {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.piProd fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.piProd fun _ : J' => A := by
  refine le_antisymm (piProd_eq_gt_map_one_matrix_tensor P A) ?_
  rw [← Sub.map_one_matrix_eq (Sub.piProd fun _ : J' => A), ← Matrix.one_kronecker_one, ← h]
  nth_rw 1 [← Matrix.mul_one (1 : Matrix ι ι R)]
  rw [Matrix.mul_kronecker_mul, ← map_eq_map_mul]
  exact map_le_map2 _ (piProd_eq_gt_map_one_matrix_tensor Q A)

omit [Fintype κ] [Fintype J] in
theorem selMat_mul_eq_submatrix (f : κ → ι) (t : Matrix ι J R) : selMat R f * t = t.submatrix f id := eqOne_mul_eq_submatrix f t

omit [Fintype ι] [Fintype J] in
theorem mul_selMat_eq_submatrix (t : Matrix J κ R) (e : κ ≃ ι) : t * selMat R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i) (fun k _ h => ?_) (by simp)]
  · simp [selMat]
  · simp [selMat, ← e.symm_apply_eq, h.symm]

theorem dimOf_map_sub_eq {M : FinSystem.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : dimOf (A.map t : M.Sub κ) = dimOf A := by
  rw [dimOf_eq_dimOf_map t A, pullback_bot_sub_eq2 h, inf_bot_eq, dimOf_bot_sub_eq, add_zero]

theorem dimOf_map_selMat_sub {M : FinSystem.{u} R} (e : κ ≃ ι) (A : M.Sub ι) : dimOf (A.map (selMat R e) : M.Sub κ) = dimOf A := by
  classical
  refine dimOf_map_sub_eq (s := selMat R e.symm) ?_ A
  rw [selMat_mul_selMat_eq, e.self_comp_symm, selMat_imp_eq_one]
end Blocks

section absZeroLeAndSum
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

def eqGtLeftMulMatrix (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem eqGt_eq_repr_one (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    eqGtLeftMulMatrix b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

theorem eqGt_map_algebraMap_eq_blockDiagonal_eq_gt (b : Module.Basis n K F) (t : Matrix κ ι K) :
    eqGtLeftMulMatrix b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  simp [eqGtLeftMulMatrix, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply]

variable [Fintype ι] [Fintype κ] {M : FinSystem.{u} K}

theorem eqGt_eq_one_matrix [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E) (c' : Module.Basis m' K E)
    (t : Matrix κ ι E) :
    eqGtLeftMulMatrix c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * eqGtLeftMulMatrix c' t * ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  have h := congrFun₂ (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c c' c c'
    (Algebra.lmul K E (t k i))) l l'
  simp only [Matrix.mul_apply] at h
  simpa [eqGtLeftMulMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Algebra.leftMulMatrix_apply] using h.symm

theorem dimOf_eq_piProd_eq2 (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E) (A : M.Sub ι) :
    dimOf (M := M) ((Sub.piProd fun _ : m => A).map (eqGtLeftMulMatrix c t)) = dimOf (M := M) ((Sub.piProd fun _ : m' => A).map (eqGtLeftMulMatrix c' t)) := by
  classical
  rw [eqGt_eq_one_matrix c c', ← map_eq_map_mul, ← map_eq_map_mul, piProd_eq_gt_map (Module.Basis.toMatrix_mul_toMatrix_flip c' c)]
  refine dimOf_map_sub_eq (s := (1 : Matrix κ κ K) ⊗ₖ c'.toMatrix c) ?_ _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_kronecker_one]

theorem dimOf_eq_piProd_eq_gt_map_eqGt [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F) (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    dimOf (M := M) ((Sub.piProd fun _ : n × m => A).map (eqGtLeftMulMatrix (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * dimOf (M := M) ((Sub.piProd fun _ : n => A).map (eqGtLeftMulMatrix b t)) := by
  have hA : (Sub.piProd fun _ : n × m => A).map (selMat K (Equiv.prodAssoc ι n m)) =
      Sub.piProd fun _ : m => Sub.piProd fun _ : n => A := by
    refine Sub.ext fun y => mem_map_selMat_one.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_piProd_one_iff_eq_gt.2 fun j => mem_piProd_one_iff_eq_gt.2 fun l => mem_piProd_one_iff_eq_gt.1 hx (l, j)
    · exact ⟨y ∘ (Equiv.prodAssoc ι n m).symm, mem_piProd_one_iff_eq_gt.2 fun p => mem_piProd_one_iff_eq_gt.1 (mem_piProd_one_iff_eq_gt.1 hy p.2) p.1, rfl⟩
  have ht : selMat K (Equiv.prodAssoc κ n m) * eqGtLeftMulMatrix (b.smulTower d) (t.map (algebraMap F E)) =
      (Matrix.blockDiagonal fun _ : m => eqGtLeftMulMatrix b t) * selMat K (Equiv.prodAssoc ι n m) := by
    rw [selMat_mul_eq_submatrix, mul_selMat_eq_submatrix]
    ext ⟨⟨k, l⟩, j⟩ ⟨i, l', j'⟩
    simp [eqGtLeftMulMatrix, Algebra.smulTower_leftMulMatrix_algebraMap, Matrix.blockDiagonal_apply]
  rw [← dimOf_map_selMat_sub (Equiv.prodAssoc κ n m), map_eq_map_mul, ht, ← map_eq_map_mul, hA, piProd_map_blockDiagonal_eq_gt_eq_piProd, dimOf_piProd_sub_eq]
  simp

theorem card_mul_dimOf_eq (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * dimOf (M := M) ((Sub.piProd fun _ : m => A).map (eqGtLeftMulMatrix c (t.map φ))) =
      Fintype.card m * dimOf (M := M) ((Sub.piProd fun _ : n => A).map (eqGtLeftMulMatrix b t)) := by
  let _ : Algebra F E := φ.toAlgebra
  have : IsScalarTower K F E := .of_algHom φ
  have : Module.Finite K E := .of_basis c
  have : Module.Finite F E := .of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  have card : Fintype.card m = Fintype.card n * Fintype.card (Fin (Module.finrank F E)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (c.indexEquiv (b.smulTower d))]
  rw [dimOf_eq_piProd_eq2 c (b.smulTower d), card, Nat.cast_mul, mul_assoc]
  exact congrArg _ (dimOf_eq_piProd_eq_gt_map_eqGt b d t A)

theorem piProd_eq_gt_piProd (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.piProd fun _ : n => Sub.piProd U).map (eqGtLeftMulMatrix b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.along (fun r => eqGtLeftMulMatrix b t r p) (U p.1) : M.Sub (κ × n)) := by
  have hU : (Sub.piProd fun p : ι × n => U p.1).map (selMat K (Equiv.prodAssoc Unit ι n)) =
      Sub.piProd fun _ : n => Sub.piProd U := by
    refine Sub.ext fun y => mem_map_selMat_one.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_piProd_one_iff_eq_gt.2 fun l => mem_piProd_one_iff_eq_gt.2 fun i => mem_piProd_one_iff_eq_gt.1 hx (i, l)
    · exact ⟨y ∘ (Equiv.prodAssoc Unit ι n).symm, mem_piProd_one_iff_eq_gt.2 fun p => mem_piProd_one_iff_eq_gt.1 (mem_piProd_one_iff_eq_gt.1 hy p.2) p.1, rfl⟩
  rw [iSup_along_eq_gt_eq_piProd, ← hU, map_eq_map_mul, mul_selMat_eq_submatrix]
  rfl
end absZeroLeAndSum

end CoreLib.NSExistsIntermediateField
