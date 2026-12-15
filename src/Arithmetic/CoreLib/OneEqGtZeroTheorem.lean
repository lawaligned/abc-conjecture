module

public import Arithmetic.CoreLib.PowerOfEqAuxEq

@[expose] public section

open Finset Filter Topology

namespace CoreLib

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def boxProd {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, Σ i, X i v) : ℚ :=
  ∑ i, if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}

def oneEqGtZeroTheorem (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ :=
  if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

theorem boxProd_eq_sum_oneEq (T : ∀ i, (∀ v, W i v) → ℚ) : boxProd T = ∑ i, oneEqGtZeroTheorem T i := by
  funext z
  simp only [boxProd, oneEqGtZeroTheorem, Finset.sum_apply]

theorem oneEq_eq_gt_eq (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    oneEqGtZeroTheorem T i (fun v => ⟨i, x v⟩) = T i x :=
  dite_eq_left fun _ => rfl

theorem one_eq7 {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : oneEqGtZeroTheorem T i z ≠ 0) (v : V) :
    (z v).1 = i := by
  by_contra fn94
  exact h (dite_eq_right fun h6 => fn94 (h6 v))

theorem mem_range_eq_gt {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : oneEqGtZeroTheorem T i z ≠ 0)
    (v : V) : z v ∈ Set.range (Sigma.mk (β := fun i => W i v) i) := by
  obtain rfl := one_eq7 h v
  exact ⟨(z v).2, rfl⟩

theorem boxProd_eq_gt_eq2 [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    boxProd T (fun v => ⟨i, x v⟩) = T i x := by
  rw [boxProd_eq_sum_oneEq, Finset.sum_apply, Fintype.sum_eq_single i, oneEq_eq_gt_eq]
  intro j hj
  by_contra h6
  exact hj (one_eq7 h6 (Classical.arbitrary V)).symm

theorem eq_gt2 {T : ∀ i, (∀ v, W i v) → ℚ} {z : ∀ v, Σ i, W i v} (h : boxProd T z ≠ 0) :
    ∃ (i : ι) (x : ∀ v, W i v), z = fun v => ⟨i, x v⟩ := by
  rw [boxProd_eq_sum_oneEq, Finset.sum_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  choose x hx using mem_range_eq_gt hi
  exact ⟨i, x, funext fun v => (hx v).symm⟩

theorem boxProd_eq_sum_eq [∀ i v, Fintype (W i v)] (A : ∀ v, X v → (Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    fn15 A (boxProd T) = ∑ i, fn15 (fun v x y => A v x ⟨i, y⟩) (T i) := by
  classical
  rw [boxProd_eq_sum_oneEq, sum_mem_eq_sum4]
  refine sum_congr rfl fun i _ => ?_
  rw [eq_gt_eq_gt_eq_gt A (fun v => Sigma.mk (β := fun i => W i v) i) (fun _ => sigma_mk_injective)
    fun _ => mem_range_eq_gt]
  simp only [oneEq_eq_gt_eq]

end CoreLib
