module

public import Arithmetic.CoreLib.Convexity.StructureEqMemDecidableEq
import Arithmetic.CoreLib.Convexity.Lemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace Convexity
variable {X : Type*} [MetricSpace X] [Convexity X]

theorem proj_mem_and_mem_dist_proj_pow {K : Set X} (h : IsClosedConvex K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (and_of_exists K x).choose_spec h
theorem proj_mem {K : Set X} (h : IsClosedConvex K) (x : X) : proj K x ∈ K := (proj_mem_and_mem_dist_proj_pow h x).1
theorem dist_structureEq_pow_add_sum_mem_mul [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (z : X) : dist z (structureEqMemDecidableEq s w x) ^ 2 + ∑ i ∈ s, w i * dist (structureEqMemDecidableEq s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 := (sum_of_exists s w x).choose_spec h0 h1 z
theorem dist_proj_le_dist {K : Set X} (h : IsClosedConvex K) (x : X) {y : X} (hy : y ∈ K) : dist x (proj K x) ≤ dist x y :=
  NSMemIccZero.dist_proj_le_dist h x hy
theorem eq_proj {K : Set X} (h : IsClosedConvex K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x :=
  NSMemIccZero.eq_proj h hp hd
theorem proj_eq3 {K : Set X} (h : IsClosedConvex K) {x : X} (hx : x ∈ K) : proj K x = x :=
  NSMemIccZero.proj_eq3 h hx
theorem proj_eq_proj {K K' : Set X} (h : IsClosedConvex K) (h' : IsClosedConvex K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  NSMemIccZero.proj_eq_proj h h' hs hx
theorem proj_eq_proj3 {Y : Type*} [MetricSpace Y] [Convexity Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : IsClosedConvex K) (x : X) : f (proj K x) = proj (f '' K) (f x) :=
  NSMemIccZero.proj_eq_proj3 hf h x
theorem lipschitzWith_one_proj {K : Set X} (h : IsClosedConvex K) : LipschitzWith 1 (proj K) :=
  NSMemIccZero.lipschitzWith_one_proj h
theorem smul_eq_and_dist_le2 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  NSMemIccZero.smul_eq_and_dist_le2 x r h
theorem isClosedConvex4 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : IsClosedConvex (MulAction.fixedPoints G X) :=
  NSMemIccZero.isClosedConvex4 h
theorem tendsto_eq_gt_proj_atTop_proj {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X} (h : ∀ n, IsClosedConvex (K n))
    (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  NSMemIccZero.tendsto_eq_gt_proj_atTop_proj h hK ne x
theorem closure_tendsto_eq_gt_proj {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X} (h : ∀ n, IsClosedConvex (K n))
    (hK : Monotone K) (x : X) : IsClosedConvex (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨NSMemIccZero.isClosedConvex_closure h hK, NSMemIccZero.closure_tendsto_eq_gt_proj h hK x⟩
theorem smul_eq_and_dist_le {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X} (hK : IsClosedConvex K)
    (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  NSMemIccZero.smul_eq_and_dist_le hK x r hx h
section Sec94
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
theorem structureEq_mem {K : Set X} (hK : IsClosedConvex K) (hx : ∀ i ∈ s, x i ∈ K) : structureEqMemDecidableEq s w x ∈ K :=
  NSMemIccZero.structureEq_mem s w x h0 h1 hK hx
theorem structureEq_eq_structureEq_eq_gt {Y : Type*} [MetricSpace Y] [Convexity Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (structureEqMemDecidableEq s w x) = structureEqMemDecidableEq s w fun i => f (x i) :=
  NSMemIccZero.structureEq_eq_structureEq_eq_gt s w x h0 h1 hf
theorem dist_structureEq_le_sum_mem_mul_dist (y : ι → X) : dist (structureEqMemDecidableEq s w x) (structureEqMemDecidableEq s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  NSMemIccZero.dist_structureEq_le_sum_mem_mul_dist s w x h0 h1 y
theorem structureEq_eq_gt_eq_gt_eq_structureEq {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    structureEqMemDecidableEq t (fun k => w (e k)) (fun k => x (e k)) = structureEqMemDecidableEq s w x :=
  NSMemIccZero.structureEq_eq_gt_eq_gt_eq_structureEq s w x h0 h1 t e he
end Sec94
theorem structureEq_univ_eq_gt_one_div_card [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) :
    structureEqMemDecidableEq Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y :=
  NSMemIccZero.structureEq_univ_eq_gt_one_div_card y
end Convexity

end CoreLib
