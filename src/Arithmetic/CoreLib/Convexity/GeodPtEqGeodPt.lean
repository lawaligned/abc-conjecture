module

public import Arithmetic.CoreLib.Convexity.IsClosedConvex
import Arithmetic.CoreLib.Convexity.OneDivMemIoo
import Arithmetic.CoreLib.Convexity.Convexity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace Convexity
variable {X : Type*} [MetricSpace X] [Convexity X]

theorem dist_geodPt_le_one_sub_mul_dist (x y x' y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (geodPt x y t) (geodPt x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' :=
  NSDistPowLe.dist_geodPt_le_one_sub_mul_dist x y x' y' ht
theorem aux22 (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' :=
  NSDistPowLe.aux22 x x' y y'
theorem geodPt_eq_geodPt2 {Y : Type*} [MetricSpace Y] [Convexity Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (geodPt x y t) = geodPt (f x) (f y) t :=
  NSDistPowLe.geodPt_eq_geodPt2 hf h ht
theorem dist_geodPt_eq_mul_dist (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist x (geodPt x y t) = t * dist x y :=
  NSDistPowLe.dist_geodPt_eq_mul_dist x y ht
theorem dist_geodPt_eq_one_sub_mul_dist (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (geodPt x y t) y = (1 - t) * dist x y :=
  NSDistPowLe.dist_geodPt_eq_one_sub_mul_dist x y ht
theorem eq_geodPt2 {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = geodPt x y t :=
  NSDistPowLe.eq_geodPt2 ht h₁ h₂
theorem mid_eq_mid (x y : X) : mid x y = mid y x :=
  NSDistPowLe.mid_eq_mid x y
theorem dist_mid_pow_le_dist_pow_add (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  NSDistPowLe.dist_mid_pow_le_dist_pow_add x y z
theorem tendsto_eq_gt_geodPt {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => geodPt (x i) (y i) (t i)) l (𝓝 (geodPt a b τ)) :=
  NSDistPowLe.tendsto_eq_gt_geodPt hx hy ht h hτ
theorem add_le5 (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  NSDistPowLe.add_le5 a b c d
theorem dist_geodPt_pow_eq_pow_mul_dist {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (geodPt x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (geodPt z x s) (geodPt z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) :=
  NSDistPowLe.dist_geodPt_pow_eq_pow_mul_dist hτ h hs ht
theorem geodPt_eq_geodPt {Y : Type*} [MetricSpace Y] [Convexity Y] {f : X → Y} (hf : Isometry f) (x y : X)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (geodPt x y t) = geodPt (f x) (f y) t :=
  geodPt_eq_geodPt2 hf.lipschitz (hf.dist_eq x y) ht
theorem smul_geodPt_eq_geodPt_smul {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • geodPt x y t = geodPt (g • x) (g • y) t := geodPt_eq_geodPt (isometry_smul X g) x y ht
theorem MemIccZeroOneGeodPt.closure2 {K : Set X} (h : MemIccZeroOneGeodPt K) : MemIccZeroOneGeodPt (closure K) :=
  NSDistPowLe.memIcc_closure h
theorem MemIccZeroOneGeodPt.aux289 {ι : Sort*} {K : ι → Set X} (h : ∀ i, MemIccZeroOneGeodPt (K i)) : MemIccZeroOneGeodPt (⋂ i, K i) :=
  fun x hx y hy t ht => Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht
theorem MemIccZeroOneGeodPt.inter2 {K K' : Set X} (h : MemIccZeroOneGeodPt K) (h' : MemIccZeroOneGeodPt K') : MemIccZeroOneGeodPt (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
theorem IsClosedConvex.isClosedConvex_univ_set [Nonempty X] : IsClosedConvex (Set.univ : Set X) := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, by simp⟩
theorem IsClosedConvex.inter2 {K K' : Set X} (h : IsClosedConvex K) (h' : IsClosedConvex K') (ne : (K ∩ K').Nonempty) : IsClosedConvex (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.inter2 h'.convex, ne⟩
theorem IsClosedConvex.aux289 {ι : Sort*} {K : ι → Set X} (h : ∀ i, IsClosedConvex (K i)) (ne : (⋂ i, K i).Nonempty) :
    IsClosedConvex (⋂ i, K i) := ⟨isClosed_iInter fun i => (h i).closed, .aux289 fun i => (h i).convex, ne⟩
theorem memIcc_abs_eq {Y : Type*} [MetricSpace Y] [Convexity Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : MemIccZeroOneGeodPt {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [geodPt_eq_geodPt hf x y ht, geodPt_eq_geodPt hg x y ht, hx, hy]
theorem isClosedConvex_range {Y : Type*} [MetricSpace Y] [Convexity Y] [Nonempty X] {f : X → Y} (hf : Isometry f) :
    IsClosedConvex (Set.range f) :=
  NSDistPowLe.isClosedConvex_range hf
theorem IsClosedConvex.convexity2 {K : Set X} (h : IsClosedConvex K) : Convexity K :=
  NSDistPowLe.convexity h
theorem IsClosedConvex.eq_geodPt_eq_geodPt {K : Set X} (h : IsClosedConvex K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.convexity2; geodPt x y t : K) : X) = geodPt (x : X) y t :=
  haveI := h.convexity2; geodPt_eq_geodPt isometry_subtype_coe x y ht
omit [Convexity X] in
theorem convexity3 [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : Convexity X :=
  NSDistPowLe.convexity3 hD h
instance (priority := 100) convexityInst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : Convexity E :=
  NSDistPowLe.convexityInst
end Convexity

end CoreLib
