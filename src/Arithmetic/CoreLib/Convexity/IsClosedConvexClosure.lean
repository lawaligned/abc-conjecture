module

public import Arithmetic.CoreLib.Convexity.StructureEqMemDecidableEq

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace CoreLib.Convexity.NSMemIccZero
variable {X : Type*} [MetricSpace X] [Convexity X]

theorem proj_mem_and_mem_dist_proj_pow {K : Set X} (h : IsClosedConvex K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (and_of_exists K x).choose_spec h

theorem proj_mem {K : Set X} (h : IsClosedConvex K) (x : X) : proj K x ∈ K := (proj_mem_and_mem_dist_proj_pow h x).1

theorem dist_proj_le_dist {K : Set X} (h : IsClosedConvex K) (x : X) {y : X} (hy : y ∈ K) : dist x (proj K x) ≤ dist x y := by
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  linarith [(proj_mem_and_mem_dist_proj_pow h x).2 y hy, sq_nonneg (dist (proj K x) y)]

omit [Convexity X] in
theorem eq153 {x y : X} (h : dist x y ^ 2 ≤ 0) : x = y :=
  eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem eq_proj {K : Set X} (h : IsClosedConvex K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x := by
  refine (eq153 ?_).symm
  linarith [(proj_mem_and_mem_dist_proj_pow h x).2 p hp, pow_le_pow_left₀ dist_nonneg hd 2]

theorem proj_eq3 {K : Set X} (h : IsClosedConvex K) {x : X} (hx : x ∈ K) : proj K x = x :=
  (eq_proj h hx (by rw [dist_self]; exact dist_nonneg)).symm

theorem proj_eq_proj {K K' : Set X} (h : IsClosedConvex K) (h' : IsClosedConvex K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  (eq_proj h hx (dist_proj_le_dist h' x (hs (proj_mem h x)))).symm

theorem isClosedConvex2 {Y : Type*} [MetricSpace Y] [Convexity Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : IsClosedConvex K) : IsClosedConvex (f '' K) := by
  refine ⟨hf.isClosedEmbedding.isClosedMap K h.closed, ?_, h.ne.image f⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht
  exact ⟨geodPt x y t, h.convex x hx y hy t ht, geodPt_eq_geodPt hf x y ht⟩

theorem proj_eq_proj3 {Y : Type*} [MetricSpace Y] [Convexity Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : IsClosedConvex K) (x : X) : f (proj K x) = proj (f '' K) (f x) := by
  have h' := isClosedConvex2 hf h
  refine eq_proj h' ⟨_, proj_mem h x, rfl⟩ ?_
  obtain ⟨y, hy, hy'⟩ := proj_mem h' (f x)
  rw [← hy', hf.dist_eq, hf.dist_eq]
  exact dist_proj_le_dist h x hy

theorem le114 {d r : ℝ} (hr : 0 ≤ r) (h : 2 * d ^ 2 ≤ 2 * d * r) : d ≤ r := by
  by_contra hlt
  have hlt := not_le.1 hlt
  nlinarith

theorem lipschitzWith_one_proj {K : Set X} (h : IsClosedConvex K) : LipschitzWith 1 (proj K) := by
  refine LipschitzWith.mk_one fun x y => le114 dist_nonneg ?_
  have h₁ := (proj_mem_and_mem_dist_proj_pow h x).2 _ (proj_mem h y)
  have h₂ := (proj_mem_and_mem_dist_proj_pow h y).2 _ (proj_mem h x)
  have h₃ := aux22 x y (proj K x) (proj K y)
  rw [dist_comm (proj K y) (proj K x)] at h₂
  linarith

section Limits
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

theorem tendsto_atTop2 {p : ι → X} {a : ι → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ N n, N ≤ n → dist (p n) (p N) ^ 2 ≤ |a n - a N|) : ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  exact (h N n hn).trans_lt (by simpa [Real.dist_eq] using hN n hn)

theorem dist_le_and_tendsto {K : ι → Set X} (h : ∀ n, IsClosedConvex (K n)) (hK : Antitone K) {x : X} {r : ℝ}
    (hr : ∀ n, dist x (proj (K n) x) ≤ r) :
    ∃ q ∈ ⋂ n, K n, dist x q ≤ r ∧ Tendsto (fun n => proj (K n) x) atTop (𝓝 q) := by
  have hspec : ∀ N n, N ≤ n → dist x (proj (K N) x) ^ 2 + dist (proj (K N) x) (proj (K n) x) ^ 2 ≤
      dist x (proj (K n) x) ^ 2 := fun N n hn => (proj_mem_and_mem_dist_proj_pow (h N) x).2 _ (hK hn (proj_mem (h n) x))
  have hmono : Monotone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddAbove (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨r ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩
  obtain ⟨q, hq⟩ := tendsto_atTop2 (p := fun n => proj (K n) x) (tendsto_atTop_ciSup hmono hbdd)
    fun N n hn => le_trans (by rw [dist_comm]; linarith [hspec N n hn]) (le_abs_self _)
  refine ⟨q, Set.mem_iInter.2 fun N => ?_, le_of_tendsto' (tendsto_const_nhds.dist hq) hr, hq⟩
  exact (h N).closed.mem_of_tendsto hq (eventually_atTop.2 ⟨N, fun n hn => hK hn (proj_mem (h n) x)⟩)

theorem tendsto_eq_gt_proj_atTop_proj {K : ι → Set X} (h : ∀ n, IsClosedConvex (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := IsClosedConvex.aux289 h ne
  obtain ⟨q, hq, hd, ht⟩ := dist_le_and_tendsto h hK (x := x) (r := dist x (proj (⋂ n, K n) x))
    fun n => dist_proj_le_dist (h n) x (Set.mem_iInter.1 (proj_mem hc x) n)
  rwa [← eq_proj hc hq hd]

theorem isClosedConvex_closure {K : ι → Set X} (h : ∀ n, IsClosedConvex (K n)) (hK : Monotone K) :
    IsClosedConvex (closure (⋃ n, K n)) := by
  refine ⟨isClosed_closure, MemIccZeroOneGeodPt.closure2 fun y hy z hz t ht => ?_, Set.Nonempty.closure ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
    exact Set.mem_iUnion.2 ⟨n ⊔ k, (h _).convex y (hK le_sup_left hn) z (hK le_sup_right hk) t ht⟩
  · obtain ⟨n⟩ := ‹Nonempty ι›
    exact (h n).ne.mono (Set.subset_iUnion K n)

theorem closure_tendsto_eq_gt_proj {K : ι → Set X} (h : ∀ n, IsClosedConvex (K n)) (hK : Monotone K) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) := by
  have hc := isClosedConvex_closure h hK
  have hspec : ∀ N n, N ≤ n → dist x (proj (K n) x) ^ 2 + dist (proj (K n) x) (proj (K N) x) ^ 2 ≤
      dist x (proj (K N) x) ^ 2 := fun N n hn => (proj_mem_and_mem_dist_proj_pow (h n) x).2 _ (hK hn (proj_mem (h N) x))
  have hanti : Antitone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddBelow (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  obtain ⟨q, hq⟩ := tendsto_atTop2 (p := fun n => proj (K n) x) (tendsto_atTop_ciInf hanti hbdd)
    fun N n hn => le_trans (by linarith [hspec N n hn]) (neg_le_abs _)
  have h6 : q ∈ closure (⋃ n, K n) :=
    mem_closure_of_tendsto hq (.of_forall fun n => Set.mem_iUnion.2 ⟨n, proj_mem (h n) x⟩)
  have h8 : (⋃ n, K n) ⊆ {y | dist x q ≤ dist x y} := fun y hy => by
    obtain ⟨N, hN⟩ := Set.mem_iUnion.1 hy
    exact le_of_tendsto (tendsto_const_nhds.dist hq)
      (eventually_atTop.2 ⟨N, fun n hn => dist_proj_le_dist (h n) x (hK hn hN)⟩)
  have h9 : IsClosed {y | dist x q ≤ dist x y} := isClosed_le continuous_const (by fun_prop)
  rwa [← eq_proj hc h6 (closure_minimal h8 h9 (proj_mem hc x))]

end Limits

end CoreLib.Convexity.NSMemIccZero
