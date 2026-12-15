module

public import Arithmetic.CoreLib.Plane
public import Arithmetic.CoreLib.ImpZeroImp.PullbackInlEqAndStructLeSum

@[expose] public section

open Finset Filter Topology

namespace CoreLib.NSAddSmulMem

variable {P : Type} (G : ImpZeroImp P) (ι : Plane → P) (c : Plane)

noncomputable def eq51 : ImpZeroImp Plane := G.pullback fun p => ι (c + p)

noncomputable def pullbackEqGt (s : ℝ) : ImpZeroImp Plane :=
  ((eq51 G ι c).pullback fun p => s • p).rescaleBy |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem pullbackEq_eq_inv_mul {s : ℝ} (hs : 0 < s) (x : Struct33 Plane) :
    (pullbackEqGt G ι c s).val x = s⁻¹ * (eq51 G ι c).val (defSumLogStruct x.T fun v => s • x.y v) := by
  rw [pullbackEqGt, ImpZeroImp.rescaleBy_eq_mul, abs_of_pos hs]
  rfl

theorem pullbackEq_struct {O : MemSetImp} (h : G.Struct19 O) (s : ℝ) : (pullbackEqGt G ι c s).Struct19 O :=
  ImpZeroImp.Struct19.rescaleBy (ImpZeroImp.Struct19.pullback (ImpZeroImp.Struct19.pullback h _) _) _ _

theorem pullbackEq_defSum_eq_gt {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Struct33 Plane) :
    (pullbackEqGt G ι c s).val (defSumLogStruct x.T fun v => t • x.y v) = t * (pullbackEqGt G ι c (s * t)).val x := by
  rw [pullbackEq_eq_inv_mul G ι c hs, pullbackEq_eq_inv_mul G ι c (mul_pos hs ht), ← mul_assoc t, mul_inv_rev,
    mul_inv_cancel_left₀ ht.ne']
  simp only [smul_smul]

variable {ι c} {H : Set Plane}

theorem add_smul_mem2 (hc : H ∈ 𝓝 c) (p : Plane) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H := by
  have h : Continuous fun s : ℝ => c + s • p := by fun_prop
  exact nhdsWithin_le_nhds (h.tendsto' 0 c (by simp) hc)

theorem defSum_eq_gt_smul (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : Struct33 Plane) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (eq51 G ι c).val (defSumLogStruct x.T fun v => r • x.y v) ≤ r * (eq51 G ι c).val x := by
  have h := G.aux104 x.T (fun _ => ι c) (fun v => ι (c + x.y v)) (fun v => ι (c + r • x.y v)) hr fun v => by
    have hm : c + r • x.y v ∈ H := hH.add_smul_mem hc (hx v) hr
    rw [hι _ hc _ hm, hι _ hc _ (hx v), hι _ hm _ (hx v), dist_self_add_right, dist_self_add_right, dist_add_left,
      dist_comm, dist_eq_norm, show x.y v - r • x.y v = (1 - r) • x.y v by module, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    exact ⟨rfl, rfl⟩
  rw [G.impFintypeDecidableEqFintypeImp x.T (fun _ => ι c) fun _ _ => rfl, mul_zero, zero_add] at h
  exact h

theorem pullbackEq_le (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : Struct33 Plane) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (pullbackEqGt G ι c r).val x ≤ (eq51 G ι c).val x := by
  rw [pullbackEq_eq_inv_mul G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact defSum_eq_gt_smul G hH hc hι x hx ⟨hr.1.le, hr.2⟩

theorem tendsto_eq_gt_pullbackEq (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : Struct33 Plane) : ∃ a, Tendsto (fun s => (pullbackEqGt G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨s₀, hs₀, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 fun v => add_smul_mem2 hc (x.y v))
  refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hs₀) (fun s hs t ht hst => ?_)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact ImpZeroImp.zero_le29 ..⟩⟩
  have hr : s / t ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
  have h := pullbackEq_le G hH (mem_of_mem_nhds hc) hι (defSumLogStruct x.T fun v => t • x.y v) (hmem ht) hr
  rw [pullbackEq_defSum_eq_gt G ι c hr.1 ht.1, div_mul_cancel₀ _ ht.1.ne'] at h
  show (pullbackEqGt G ι c s).val x ≤ (pullbackEqGt G ι c t).val x
  rwa [pullbackEq_eq_inv_mul G ι c ht.1, le_inv_mul_iff₀ ht.1]

theorem pullbackEq_eq_dist (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) (p q : Plane) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (pullbackEqGt G ι c s).d p q = dist p q := by
  filter_upwards [add_smul_mem2 hc p, add_smul_mem2 hc q, self_mem_nhdsWithin] with s hp hq hs
  rw [pullbackEqGt, eq51, ImpZeroImp.rescaleBy_eq_mul5, ImpZeroImp.pullback_eq, ImpZeroImp.pullback_eq, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, inv_mul_cancel_left₀ (abs_pos.2 (ne_of_gt hs)).ne']

theorem pred9 (F : Flat) (h : ∀ x, Tendsto (fun s => (pullbackEqGt G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.Pred35 := fun x t ht => by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]
    exact F.impFintypeDecidableEqFintypeImp x.T _ fun u v => by simp
  have hmul : Tendsto (fun s : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const t).tendsto' 0 0 (zero_mul t)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h _) ((((h x).comp hmul).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (pullbackEq_defSum_eq_gt G ι c hs ht x).symm

theorem le_of_exists_flat (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.Pred35 ∧ (∀ O, G.Struct19 O → F.Struct19 O) ∧
      ∀ x : Struct33 Plane, (∀ v, c + x.y v ∈ H) → F.val x ≤ (eq51 G ι c).val x := by
  choose f hf using tendsto_eq_gt_pullbackEq G hH hc hι
  obtain ⟨F, rfl, x2⟩ := ImpZeroImp.struct_of_exists_impZero (pullbackEqGt G ι c) f hf
  have h6 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (ImpZeroImp.tendsto_eq_gt7 hf p q)
      (tendsto_const_nhds.congr' ((pullbackEq_eq_dist G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, h6⟩, pred9 G _ hf, fun O hO => x2 O (.of_forall (pullbackEq_struct G ι c hO)),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact pullbackEq_le G hH (mem_of_mem_nhds hc) hι x hx hs

end CoreLib.NSAddSmulMem
