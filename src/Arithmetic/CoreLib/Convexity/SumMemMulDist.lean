module

public import Arithmetic.CoreLib.Convexity.IsClosedConvexClosure
import Arithmetic.CoreLib.GeodPtEqDivZeroEq

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace CoreLib.Convexity.NSMemIccZero
variable {X : Type*} [MetricSpace X] [Convexity X]

section Sec94
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem dist_structureEq_pow_add_sum_mem_mul (z : X) : dist z (structureEqMemDecidableEq s w x) ^ 2 + ∑ i ∈ s, w i * dist (structureEqMemDecidableEq s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 := (sum_of_exists s w x).choose_spec h0 h1 z

theorem sum_mem_mul_dist (z : X) : ∑ i ∈ s, w i * dist (structureEqMemDecidableEq s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (dist_structureEq_pow_add_sum_mem_mul s w x h0 h1 z)

theorem eq_structureEq {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (structureEqMemDecidableEq s w x) (x i) ^ 2) : b = structureEqMemDecidableEq s w x :=
  eq153 (by linarith [dist_structureEq_pow_add_sum_mem_mul s w x h0 h1 b])

theorem structureEq_mem {K : Set X} (hK : IsClosedConvex K) (hx : ∀ i ∈ s, x i ∈ K) : structureEqMemDecidableEq s w x ∈ K := by
  have h : proj K (structureEqMemDecidableEq s w x) = structureEqMemDecidableEq s w x := by
    refine eq_structureEq s w x h0 h1 (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi))
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) ((proj_mem_and_mem_dist_proj_pow hK (structureEqMemDecidableEq s w x)).2 _ (hx i hi))
  rw [← h]
  exact proj_mem hK _

theorem structureEq_eq_structureEq_eq_gt {Y : Type*} [MetricSpace Y] [Convexity Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (structureEqMemDecidableEq s w x) = structureEqMemDecidableEq s w fun i => f (x i) := by
  obtain ⟨b, hb⟩ := structureEq_mem s w (fun i => f (x i)) h0 h1 (isClosedConvex_range hf) fun i _ => ⟨x i, rfl⟩
  refine eq_structureEq s w (fun i => f (x i)) h0 h1 ?_
  rw [← hb]
  simp only [hf.dist_eq]
  exact sum_mem_mul_dist s w x h0 h1 b

theorem dist_structureEq_le_sum_mem_mul_dist (y : ι → X) : dist (structureEqMemDecidableEq s w x) (structureEqMemDecidableEq s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  set b := structureEqMemDecidableEq s w x with hb
  set c := structureEqMemDecidableEq s w y with hc
  refine le114 (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  have h₁ := dist_structureEq_pow_add_sum_mem_mul s w x h0 h1 c
  have h₂ := dist_structureEq_pow_add_sum_mem_mul s w y h0 h1 b
  rw [← hb, dist_comm c b] at h₁
  rw [← hc] at h₂
  have h₃ : ∑ i ∈ s, (w i * dist b (y i) ^ 2 + w i * dist c (x i) ^ 2 - w i * dist b (x i) ^ 2 -
      w i * dist c (y i) ^ 2) ≤ ∑ i ∈ s, 2 * dist b c * (w i * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => by linarith [mul_le_mul_of_nonneg_left (aux22 b c (x i) (y i)) (h0 i hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h₃
  linarith

theorem structureEq_eq_gt_eq_gt_eq_structureEq {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    structureEqMemDecidableEq t (fun k => w (e k)) (fun k => x (e k)) = structureEqMemDecidableEq s w x := by
  have hsum : ∀ F : ι → ℝ, ∑ k ∈ t, F (e k) = ∑ i ∈ s, F i := fun F => Finset.sum_equiv e he fun _ _ => rfl
  refine eq_structureEq s w x h0 h1 ?_
  have h := sum_mem_mul_dist t (fun k => w (e k)) (fun k => x (e k)) (fun k hk => h0 _ ((he k).1 hk))
    ((hsum w).trans h1) (structureEqMemDecidableEq s w x)
  rwa [hsum fun i => w i * dist (structureEqMemDecidableEq s w x) (x i) ^ 2,
    hsum fun i => w i * dist (structureEqMemDecidableEq t (fun k => w (e k)) fun k => x (e k)) (x i) ^ 2] at h

end Sec94

end CoreLib.Convexity.NSMemIccZero
