module

public import Arithmetic.CoreLib.Networks.HalfPerimeterEqMulRange

@[expose] public section

open Finset Filter Topology TopologicalSpace
noncomputable section
namespace CoreLib.Networks.NSEq7

def Eq7 (δ : ℝ) (K K' : Set Plane) : Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ

private theorem convex2 {K : Set Plane} (hK : IsClosed K)
    (h : ∀ δ > 0, ∃ K' : Set Plane, Convex ℝ K' ∧ Eq7 δ K K' ∧ Eq7 δ K' K) : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K', hc, h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', x2⟩ := h1 q hq
  obtain ⟨r, hr, x3⟩ := h2 _ (hc hp' hq' ha hb hab)
  refine ⟨r, hr, (dist_triangle _ (a • p' + b • q') _).trans_lt ?_⟩
  have h3 : dist (a • p + b • q) (a • p' + b • q') ≤ a * (ε / 3) + b * (ε / 3) := by
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    gcongr
  rw [← add_mul, hab] at h3
  linarith

theorem nonempty_and_isCompact_and {ι : Type} (𝒰 : Ultrafilter ι) {L : Set Plane} (hL : IsCompact L) (f3 : ι → Set Plane)
    (h : ∀ i, (f3 i).Nonempty ∧ IsCompact (f3 i) ∧ Convex ℝ (f3 i) ∧ f3 i ⊆ L) :
    ∃ K : Set Plane, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), Eq7 δ K (f3 i) ∧ Eq7 δ (f3 i) K := by
  let C : ι → NonemptyCompacts Plane := fun i => ⟨⟨f3 i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨K, hKL, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds (𝒰.map C)
    (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact Eventually.of_forall fun i => (h i).2.2.2)
  have h8 : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), Eq7 δ K (f3 i) ∧ Eq7 δ (f3 i) K := fun δ hδ => by
    filter_upwards [Metric.tendsto_nhds.1 (show Tendsto C 𝒰 (𝓝 K) from hlim) δ hδ] with i hi
    rw [NonemptyCompacts.dist_eq] at hi
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C i).nonempty K.nonempty
      (C i).isCompact.isBounded K.isCompact.isBounded
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hp hi hfin
      exact ⟨q, hq, by rw [dist_comm]; exact hpq.le⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (s := (C i : Set Plane)) hp hi hfin
      exact ⟨q, hq, hpq.le⟩
  refine ⟨K, ⟨K.nonempty, K.isCompact, convex2 K.isCompact.isClosed fun δ hδ => ?_, hKL⟩, h8⟩
  obtain ⟨i, hi⟩ := (h8 δ hδ).exists
  exact ⟨f3 i, (h i).2.2.1, hi⟩

def fn178 (c : Plane) (τ : ℝ) (p : Plane) : Plane := (1 - τ) • p + τ • c

open Pointwise in
theorem mul_eq_one_sub {K : Set Plane} (hK : Bornology.IsBounded K) (h6 : K.Nonempty) (c : Plane) {τ : ℝ} (hτ : τ ≤ 1) :
    mul6 (fn178 c τ '' K) = (1 - τ) * mul6 K := by
  have e : fn178 c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]
    rfl
  rw [e, mul_add_eq_mul4 (hK.smul₀ _) Bornology.isBounded_singleton h6.smul_set (Set.singleton_nonempty _),
    mul_smul_eq_mul hK (sub_nonneg.2 hτ), mul_eq_zero19, add_zero]

private theorem smul_sub_add_mem {K : Set Plane} (h6 : K.Nonempty) : ∃ (S : Set Plane) (c : Plane) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, h8, hind⟩ := exists_affineIndependent ℝ Plane K
  have hfin : S.Finite := (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance
  have hS : S.Nonempty := by
    rw [← affineSpan_nonempty ℝ, h8, affineSpan_nonempty]
    exact h6
  obtain ⟨_, c, hc, -⟩ := (hS.mono (subset_convexHull ℝ S)).intrinsicInterior (convex_convexHull ℝ S)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hK : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, h8]
    exact subset_affineSpan ℝ K
  refine ⟨S, c, r, hfin, hSK, interior_subset (s := Subtype.val ⁻¹' _) hc, hr, fun p hp q hq t ht => ?_⟩
  refine @hball ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hK hp) (hK hq) c.2⟩ ?_
  simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]

theorem nonempty_and_set_plane_of_exists_mem {K : Set Plane} (h6 : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset Plane, S.Nonempty ∧ (S : Set Plane) ⊆ K ∧
      fn178 c τ '' K ⊆ convexHull ℝ (S : Set Plane) := by
  obtain ⟨S₀, c, r, x2, x3, hc₀, hr, hball⟩ := smul_sub_add_mem h6
  refine ⟨c, convexHull_min x3 hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, x4, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  have h8 : ∀ p ∈ K, ∃ q ∈ N, dist p q < τ * r := fun p hp => by simpa using hcover hp
  refine ⟨(x2.union hfin).toFinset, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, -⟩ := h8 _ h6.choose_spec
    exact ⟨q, by simp [hq]⟩
  · simpa using ⟨x3, x4⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := h8 p hp
    rw [Set.Finite.coe_toFinset]
    have h9 : ‖((1 - τ) / τ) • (p - q)‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hτ1) hτ.le), ← dist_eq_norm,
        div_mul_eq_mul_div, div_lt_iff₀ hτ]
      nlinarith [dist_nonneg (x := p) (y := q)]
    have hmem := convex_convexHull ℝ (S₀ ∪ N) (subset_convexHull ℝ _ (Or.inr hq))
      (convexHull_mono Set.subset_union_left (hball p hp q (x4 hq) _ h9)) (sub_nonneg.2 hτ1) hτ.le
      (sub_add_cancel 1 τ)
    convert hmem using 1
    rw [fn178, smul_add, smul_smul, mul_div_cancel₀ _ hτ.ne']
    module

end CoreLib.Networks.NSEq7
