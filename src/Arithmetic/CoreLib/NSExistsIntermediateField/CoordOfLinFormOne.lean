module

public import Arithmetic.CoreLib.NSExistsIntermediateField.EqGtLeftMulMatrix

@[expose] public section

open scoped BigOperators TensorProduct
open Filter
noncomputable section
namespace CoreLib.NSExistsIntermediateField
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {W : Type u} [AddCommGroup W] [Module K W] {n ι κ : Type} [Fintype n] [DecidableEq n]

def coordOf (l : K' →ₗ[K] K) : K' ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W

@[simp] theorem coordOf_tensor_eq_smul (l : K' →ₗ[K] K) (a : K') (w : W) : coordOf l (a ⊗ₜ[K] w) = l a • w := by simp [coordOf]

theorem coordOf_smul_eq_coordOf (l : K' →ₗ[K] K) (c : K') (y : K' ⊗[K] W) :
    coordOf l (c • y) = coordOf (l ∘ₗ LinearMap.mulLeft K c) y := by
  induction y with
  | add y z hy hz => simp [hy, hz]
  | tmul a w => simp [TensorProduct.smul_tmul']

def one_one (K' : Type) [Field K'] [Algebra K K'] (x : ι → W) : ι → K' ⊗[K] W := fun i => 1 ⊗ₜ x i

def inj (K' : Type) [Field K'] [Algebra K K'] [Algebra F K'] (b : Module.Basis n K F) (x : ι × n → W) :
    ι → K' ⊗[K] W := fun i => ∑ l, algebraMap F K' (b l) ⊗ₜ x (i, l)

def linForm (b : Module.Basis n K F) (π : K' →ₗ[F] F) (l : n) : K' →ₗ[K] K := b.coord l ∘ₗ π.restrictScalars K

def coordOfLinFormOne (b : Module.Basis n K F) (π : K' →ₗ[F] F) (y : ι → K' ⊗[K] W) : ι × n → W :=
  fun p => coordOf (linForm b π p.2) (y p.1)

variable (b : Module.Basis n K F) (π : K' →ₗ[F] F)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem linForm_eq_repr (l : n) (a : K') : linForm b π l a = b.repr (π a) l := rfl

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem aux124 (x x' : ι × n → W) : inj K' b (x + x') = inj K' b x + inj K' b x' := by
  funext i
  simp [inj, TensorProduct.tmul_add, Finset.sum_add_distrib]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem inj_zero_imp_eq : inj K' b (0 : ι × n → W) = 0 := by
  funext i
  simp [inj]

omit [Fintype n] [DecidableEq n] in
theorem coordOf_add_eq_coordOf (y y' : ι → K' ⊗[K] W) : coordOfLinFormOne b π (y + y') = coordOfLinFormOne b π y + coordOfLinFormOne b π y' := by
  funext p
  simp [coordOfLinFormOne]

omit [Fintype n] [DecidableEq n] in
theorem coordOf_zero_imp_tensor : coordOfLinFormOne b π (0 : ι → K' ⊗[K] W) = 0 := by
  funext p
  simp [coordOfLinFormOne]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem inj_eq_sum_algebraMap (x : ι × n → W) : inj K' b x = ∑ l, algebraMap F K' (b l) • one_one (K := K) K' fun i => x (i, l) := by
  funext i
  simp [inj, one_one, TensorProduct.smul_tmul', Algebra.smul_def]

def eqGtEqOneZero (b : Module.Basis n K F) (ι : Type) [DecidableEq ι] : Matrix ι (ι × n) F :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem actOn_tensor_eqGt_map [Fintype ι] [DecidableEq ι] (x : ι × n → W) :
    actOn (K' ⊗[K] W) ((eqGtEqOneZero b ι).map (algebraMap F K')) (one_one K' x) = inj K' b x := by
  funext i
  simp [actOn_eq_sum_smul, eqGtEqOneZero, one_one, inj, Fintype.sum_prod_type, apply_ite (algebraMap F K'), TensorProduct.smul_tmul',
    Algebra.smul_def]

omit [DecidableEq n] in
theorem sum_algebraMap_tensor_repr (s : F) (w : W) :
    ∑ l, algebraMap F K' (b l) ⊗ₜ[K] (b.repr s l • w) = algebraMap F K' s ⊗ₜ[K] w := by
  conv_rhs => rw [← b.sum_repr s, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

theorem inj_actOn_eqGt_eq [Fintype ι] (t : Matrix κ ι F) (x : ι × n → W) :
    inj K' b (actOn W (eqGtLeftMulMatrix b t) x) = actOn (K' ⊗[K] W) (t.map (algebraMap F K')) (inj K' b x) := by
  funext k
  simp only [inj, actOn_eq_sum_smul, eqGt_eq_repr_one, TensorProduct.tmul_sum, Fintype.sum_prod_type, Matrix.map_apply,
    Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul, ← map_mul, ← sum_algebraMap_tensor_repr b (t k _ * _)]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

theorem coordOf_linForm_algebraMap_smul (s : F) (y : K' ⊗[K] W) (l : n) :
    coordOf (linForm b π l) (algebraMap F K' s • y) = ∑ m, Algebra.leftMulMatrix b s l m • coordOf (linForm b π m) y := by
  induction y with
  | add y z hy hz => simp only [smul_add, map_add, hy, hz, Finset.sum_add_distrib]
  | tmul a w =>
    simp only [TensorProduct.smul_tmul', coordOf_tensor_eq_smul, linForm_eq_repr, algebraMap_smul, map_smul, smul_smul,
      ← Finset.sum_smul, smul_eq_mul]
    rw [← Algebra.leftMulMatrix_mulVec_repr]
    rfl

theorem coordOf_actOn_tensor_map [Fintype ι] (t : Matrix κ ι F) (y : ι → K' ⊗[K] W) :
    coordOfLinFormOne b π (actOn (K' ⊗[K] W) (t.map (algebraMap F K')) y) = actOn W (eqGtLeftMulMatrix b t) (coordOfLinFormOne b π y) := by
  funext p
  simp only [coordOfLinFormOne, actOn_eq_sum_smul, map_sum, Matrix.map_apply, coordOf_linForm_algebraMap_smul, eqGtLeftMulMatrix, Matrix.of_apply,
    Fintype.sum_prod_type]

theorem coordOf_inj_eq (h : π 1 = 1) (x : ι × n → W) : coordOfLinFormOne b π (inj K' b x) = x := by
  funext p
  have e : ∀ s : F, π (algebraMap F K' s) = s := fun s => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_eq_mul, mul_one]
  simp [coordOfLinFormOne, inj, e, Finsupp.single_apply]

theorem one_eq_one_of_exists (F K' : Type) [Field F] [Field K'] [Algebra F K'] : ∃ π : K' →ₗ[F] F, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K') ≠ 0)

omit [DecidableEq n] in
theorem sum_mem_smul_sum {J : Type} (c : Module.Basis J F K') (y : K' ⊗[K] W) : ∀ᶠ s : Finset J in atTop,
    ∑ j ∈ s, c j • ∑ l, algebraMap F K' (b l) ⊗ₜ[K] coordOf (linForm b (c.coord j) l) y = y := by
  induction y with
  | add y z hy hz =>
    filter_upwards [hy, hz] with s e e'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add, e, e']
  | tmul a w =>
    filter_upwards [eventually_ge_atTop (c.repr a).support] with s hs
    simp only [coordOf_tensor_eq_smul, linForm_eq_repr, sum_algebraMap_tensor_repr, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    congr 1
    conv_rhs => rw [← c.linearCombination_repr a, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hs _ (by simp)]
    simp [Algebra.smul_def, mul_comm]

omit [DecidableEq n] in
theorem mem20 [Finite ι] {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ π : K' →ₗ[F] F, inj K' b (coordOfLinFormOne b π y) ∈ S) : y ∈ S := by
  let c := Module.Basis.ofVectorSpace F K'
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => sum_mem_smul_sum b c (y i)).exists
  have e : ∑ j ∈ s, c j • inj K' b (coordOfLinFormOne b (c.coord j) y) = y := funext fun i => by
    rw [← hs i, Finset.sum_apply]
    rfl
  rw [← e]
  exact S.sum_mem fun j _ => S.smul_mem _ (h _)

end CoreLib.NSExistsIntermediateField
