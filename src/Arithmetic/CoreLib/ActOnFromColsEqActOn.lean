module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

def actOn {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def oplus {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem actOn_eq_sum_smul [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : actOn W t x k = ∑ i, t k i • x i := rfl
theorem actOn_mul_eq_actOn [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    actOn W (s * t) = actOn W s ∘ₗ actOn W t := by
  ext1 x; funext m
  simp only [actOn_eq_sum_smul, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem actOn_eq_actOn_mul [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    actOn W s (actOn W t x) = actOn W (s * t) x := by rw [actOn_mul_eq_actOn]; rfl
@[simp] theorem actOn_one_matrix_eq [Fintype ι] [DecidableEq ι] : actOn W (1 : Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [actOn_eq_sum_smul, Matrix.one_apply]
@[simp] theorem actOn_zero_matrix_eq [Fintype ι] : actOn W (0 : Matrix κ ι R) = 0 := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [actOn_eq_sum_smul]
theorem actOn_add_eq_actOn [Fintype ι] (s t : Matrix κ ι R) : actOn W (s + t) = actOn W s + actOn W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [actOn_eq_sum_smul, add_smul, Finset.sum_add_distrib]
theorem actOn_sub_eq_sub [Fintype ι] (t : Matrix κ ι R) : actOn W (-t) = -actOn W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [actOn_eq_sum_smul]
theorem actOn_sub_eq_actOn [Fintype ι] (s t : Matrix κ ι R) : actOn W (s - t) = actOn W s - actOn W t := by
  rw [sub_eq_add_neg, actOn_add_eq_actOn, actOn_sub_eq_sub, sub_eq_add_neg]
theorem actOn_smul_eq_smul [Fintype ι] (c : R) (t : Matrix κ ι R) : actOn W (c • t) = c • actOn W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [actOn_eq_sum_smul, Finset.smul_sum, mul_smul]
theorem actOn_zero_eq_zero [Fintype ι] (x : ι → W) : actOn W (0 : Matrix κ ι R) x = 0 := by rw [actOn_zero_matrix_eq]; rfl
theorem actOn_add_eq_actOn_add_actOn [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : actOn W (s + t) x = actOn W s x + actOn W t x := by
  rw [actOn_add_eq_actOn]; rfl
theorem actOn_sub_eq_sub_actOn [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : actOn W (-t) x = -actOn W t x := by rw [actOn_sub_eq_sub]; rfl
theorem actOn_sub_eq_actOn_sub_actOn [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : actOn W (s - t) x = actOn W s x - actOn W t x := by
  rw [actOn_sub_eq_actOn]; rfl
theorem smul_eq_smul40 [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) : actOn W (c • t) x = c • actOn W t x := by
  rw [actOn_smul_eq_smul]; rfl
theorem actOn_one_matrix_eq2 [Fintype ι] [DecidableEq ι] (x : ι → W) : actOn W (1 : Matrix ι ι R) x = x := by rw [actOn_one_matrix_eq]; rfl
theorem actOn_mul_eq_actOn2 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    actOn W (s * t) x = actOn W s (actOn W t x) := (actOn_eq_actOn_mul s t x).symm
theorem actOn_fromRows_eq_elim [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    actOn W (Matrix.fromRows s t) x = Sum.elim (actOn W s x) (actOn W t x) := by
  funext k; cases k <;> simp [actOn_eq_sum_smul]
theorem actOn_fromCols_eq_actOn [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R) (x : ι ⊕ ι' → W) :
    actOn W (Matrix.fromCols s t) x = actOn W s (fun i => x (.inl i)) + actOn W t fun k => x (.inr k) := by
  funext k; simp [actOn_eq_sum_smul, Fintype.sum_sum_type]
theorem actOn_fromBlocks_eq_elim_actOn_eq [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R) (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : actOn W (Matrix.fromBlocks a b c d) x =
      Sum.elim (actOn W a (fun i => x (.inl i)) + actOn W b fun k => x (.inr k))
        (actOn W c (fun i => x (.inl i)) + actOn W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [actOn_eq_sum_smul, Fintype.sum_sum_type]
theorem actOn_submatrix_eq_actOn [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι) (x : ι' → W) :
    actOn W (t.submatrix f e) x = actOn W t (x ∘ e.symm) ∘ f := by
  funext k
  simp only [actOn_eq_sum_smul, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by simp

open Classical in
def selMat (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem actOn_selMat_eq_funLeft [Fintype ι] (f : κ → ι) : actOn W (selMat R f) = LinearMap.funLeft R W f := by
  refine LinearMap.ext fun x => funext fun k => ?_
  rw [actOn_eq_sum_smul, Finset.sum_eq_single (f k) (fun i _ h => by simp [selMat, h]) (by simp)]
  simp [selMat, LinearMap.funLeft_apply]
theorem actOn_selMat_eq_comp [Fintype ι] (f : κ → ι) (x : ι → W) : actOn W (selMat R f) x = x ∘ f := by
  rw [actOn_selMat_eq_funLeft]; rfl
theorem selMat_mul_selMat_eq [Fintype κ] (g : μ → κ) (f : κ → ι) : selMat R g * selMat R f = selMat R (f ∘ g) := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (g m) (fun i _ h => by simp [selMat, h]) (by simp)]
  simp [selMat]
theorem selMat_imp_eq_one [DecidableEq ι] : selMat R (id : ι → ι) = 1 := by
  ext i j; simp [selMat, Matrix.one_apply, eq_comm]
theorem selMat_map_eq_selMat {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (selMat R f).map φ = selMat S f := by
  ext k i; simp [selMat, apply_ite φ]
theorem mem_oplus_iff_eq {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ oplus A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end CoreLib
