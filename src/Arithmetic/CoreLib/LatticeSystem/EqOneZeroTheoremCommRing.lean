module

public import Arithmetic.CoreLib.LatticeSystem.MapLeIffLe

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
universe u

open Classical in
def eqOneZeroTheoremCommRing (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
theorem eqOne_map_eq_eqOne {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (eqOneZeroTheoremCommRing R f).map φ = eqOneZeroTheoremCommRing S f := by
  ext k i; simp only [eqOneZeroTheoremCommRing, Matrix.map_apply]; split_ifs <;> simp
theorem eqOne_mul_eq_submatrix {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι) (t : Matrix ι μ R) :
    eqOneZeroTheoremCommRing R f * t = t.submatrix f id := by
  classical
  ext k m; simp [eqOneZeroTheoremCommRing, Matrix.mul_apply]
theorem eqOne_mul_eqOne_transpose {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) : eqOneZeroTheoremCommRing R f * (eqOneZeroTheoremCommRing R f).transpose = 1 := by
  ext k m; simp [eqOne_mul_eq_submatrix, eqOneZeroTheoremCommRing, Matrix.one_apply, hf.eq_iff]
theorem sum_eqOne_eq_gt (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J] [DecidableEq (ι × J)] :
    ∑ j : J, (eqOneZeroTheoremCommRing R fun i : ι => (i, j)).transpose * eqOneZeroTheoremCommRing R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, eqOneZeroTheoremCommRing, Matrix.one_apply, ite_and, hi, hj, @eq_comm _ i', @eq_comm _ j']
theorem sum_eqOne_unit_eq (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (eqOneZeroTheoremCommRing R fun _ : Unit => j).transpose * eqOneZeroTheoremCommRing R (fun _ : Unit => j) = 1 := by
  ext i i'
  simp [Matrix.sum_apply, Matrix.mul_apply, eqOneZeroTheoremCommRing, Matrix.one_apply, @eq_comm _ i']

section SysAction
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem actOn_eqOne_eq_gt (f : κ → ι) (x : ι → W) : actOn W (eqOneZeroTheoremCommRing R f) x = fun k => x (f k) := by
  classical
  funext k; simp [actOn_eq_sum_smul, eqOneZeroTheoremCommRing]
end SysAction

namespace LatticeSystem.Sub
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem mem_inf_one_iff {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_top x
  | insert j s hj ih => simp [Finset.inf_insert, mem_one_iff_mem_one_and_mem, ih]

theorem pullback_map_le (t : Matrix κ ι R) (B : M.Sub κ) : (B.pullback t).map t ≤ B := map_le_iff_le.2 le_rfl
theorem le_map_pullback (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).pullback t := map_le_iff_le.1 le_rfl
theorem map_le_map (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (map_le_map2 t inf_le_left) (map_le_map2 t inf_le_right)
theorem map_smul_le_map (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, A.1.smul_mem c hx, by rw [smul_eq_smul40, map_smul]⟩
theorem pullback_bot_sub_eq2 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    pullback t (⊥ : M.Sub κ) = ⊥ :=
  le_bot_iff.1 fun x hx => mem_bot_sub_one_iff_eq_zero.2 <| by
    rw [← actOn_one_matrix_eq2 (R := R) x, ← h, actOn_mul_eq_actOn2, mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 hx), LinearMap.map_zero]
theorem top_sub_map_eq [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_le_iff.1 fun y _ => ⟨actOn M.W s y, mem_top_sub_one _, by rw [← actOn_mul_eq_actOn2, h, actOn_one_matrix_eq2]⟩
theorem map_eq_pullback_one [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : A.map t = pullback (1 - t * s) ⊥ ⊓ A.pullback s := by
  refine eq213 fun y => ?_
  simp only [mem_map_one_iff_exists_mem_one, mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_sub_eq_actOn_sub_actOn, actOn_one_matrix_eq2, actOn_mul_eq_actOn2, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← actOn_mul_eq_actOn2 s, h, actOn_one_matrix_eq2]
    exact ⟨rfl, hx⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨_, h₂, h₁.symm⟩

theorem mem_pullback_eqOne_one {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.pullback (eqOneZeroTheoremCommRing R f)).1 ↔ (fun k => x (f k)) ∈ B.1 := by rw [mem_pullback_one_iff_actOn_mem_one, actOn_eqOne_eq_gt]

theorem pow_map_le_pow (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_one_iff_eq_gt_mem.2 fun k => ?_
  have : (fun _ : Unit => actOn M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [actOn_eq_sum_smul]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (mem_one_iff_eq_gt_mem.1 hx i)
theorem pow_map_eq_pow2 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  le_antisymm (pow_map_le_pow t U) <| by
    rw [← map_one_matrix_eq (pow κ U), ← h, ← map_eq_map_mul]
    exact map_le_map2 t (pow_map_le_pow s U)
theorem pow_unit_eq2 (U : M.Sub Unit) : pow Unit U = U :=
  eq213 fun x => by rw [mem_one_iff_eq_gt_mem]; exact ⟨fun h => h (), fun h _ => h⟩
theorem oplus_map_fromBlocks_zero {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R) (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.oplus A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).oplus (A'.map t') := by
  refine eq213 fun y => ?_
  simp only [mem_map_one_iff_exists_mem_one, mem_oplus_one_iff_eq_gt_inl, actOn_fromBlocks_eq_elim_actOn_eq, actOn_zero_eq_zero, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨⟨_, h, rfl⟩, _, h', rfl⟩
  · rintro ⟨⟨a, ha, e⟩, a', ha', e'⟩
    refine ⟨Sum.elim a a', ⟨ha, ha'⟩, ?_⟩
    funext k
    cases k
    exacts [congrFun e _, congrFun e' _]
theorem oplus_map_fromCols_eq {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') : (A.oplus A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  refine eq213 fun y => ?_
  simp only [mem_map_one_iff_exists_mem_one, mem_oplus_one_iff_eq_gt_inl, mem_one_iff_exists_mem_one_exists, actOn_fromCols_eq_actOn]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨Sum.elim a a', ⟨ha, ha'⟩, rfl⟩
theorem piProd_eq_inf_eq_gt_pullback_eqOne {J : Type} [Fintype J] (A : J → M.Sub ι) :
    piProd A = Finset.univ.inf fun j => (A j).pullback (eqOneZeroTheoremCommRing R fun i => (i, j)) :=
  eq213 fun x => by simp only [mem_piProd_one_iff_eq_gt, mem_inf_one_iff, mem_pullback_one_iff_actOn_mem_one, Finset.mem_univ, forall_true_left, actOn_eqOne_eq_gt]
theorem inf_eq_gt_pullback [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R) (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).pullback (P j)) ≤ B := by
  intro x hx
  have hsum : ∀ s : Finset J, actOn M.W (∑ j ∈ s, I j * P j) x = ∑ j ∈ s, actOn M.W (I j) (actOn M.W (P j) x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [actOn_zero_eq_zero]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, actOn_add_eq_actOn_add_actOn, actOn_mul_eq_actOn2, ih]
  rw [← actOn_one_matrix_eq2 (R := R) x, ← h, hsum]
  exact B.1.sum_mem fun j hj => hA j ⟨_, mem_inf_one_iff.1 hx j hj, rfl⟩
theorem map_eqOne_eq_gt {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (eqOneZeroTheoremCommRing R fun i => (i, j)).transpose ≤ piProd A := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine mem_piProd_one_iff_eq_gt.2 fun j' => ?_
  by_cases h : j' = j
  · simpa [actOn_eq_sum_smul, eqOneZeroTheoremCommRing, h] using hx
  · simp only [actOn_eq_sum_smul, eqOneZeroTheoremCommRing, Matrix.transpose_apply, Prod.mk.injEq, h, and_false, ite_false, zero_smul,
      Finset.sum_const_zero]
    exact (A j').1.zero_mem
theorem map_eqOne_eq_gt_transpose_le_inf (U : ι → M.Sub Unit) (j : ι) : (U j).map (eqOneZeroTheoremCommRing R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').pullback (eqOneZeroTheoremCommRing R fun _ => j') := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine mem_inf_one_iff.2 fun j' _ => mem_pullback_eqOne_one.2 ?_
  by_cases h : j' = j
  · simpa [actOn_eq_sum_smul, eqOneZeroTheoremCommRing, h] using hx
  · simp only [actOn_eq_sum_smul, eqOneZeroTheoremCommRing, Matrix.transpose_apply, h, ite_false, zero_smul, Finset.sum_const_zero]
    exact (U j').1.zero_mem
end LatticeSystem.Sub

end CoreLib
