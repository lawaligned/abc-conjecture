module

public import Arithmetic.CoreLib.Plane
public import Arithmetic.CoreLib.ImpZeroImp.PullbackInlEqAndStructLeSum
public import Arithmetic.CoreLib.ImpZeroImp.Lemmas
public import Arithmetic.CoreLib.ImpZeroImp.UnionFinsetEqGt
import Arithmetic.CoreLib.NSAddSmulMem.LeOfExistsFlat

@[expose] public section

open Finset Filter Topology

namespace CoreLib

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem ImpZeroImp.le_eq_gt_add {P : Type} (G : ImpZeroImp P) (ι : Plane → P) (H : Set Plane) (hH : Convex ℝ H) (c : Plane) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.Pred35 ∧ (∀ O, G.Struct19 O → F.Struct19 O) ∧
      ∀ x : Struct33 Plane, (∀ v, c + x.y v ∈ H) → F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } :=
  NSAddSmulMem.le_of_exists_flat G hH hc hι

private theorem le37 {f : Plane → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ} (hB : ∀ p, f p ≤ B)
    (a b : Plane) : f a ≤ f b := by
  have hlim : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have h := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b))) (sub_nonneg.2 hr.2) hr.1.le (sub_add_cancel ..)
  rw [smul_add, smul_inv_smul₀ hr.1.ne', show (1 - r) • b + (r • b + (a - b)) = a by module] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB _) hr.1.le))

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr; exact ImpZeroImp.ext h

theorem plane_eq_gt_defSum (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → Plane => F.val (defSumLogStruct T y) := by
  refine ⟨convex_univ, fun y _ y' _ a r ha hr h6 => ?_⟩
  obtain rfl : a = 1 - r := eq_sub_of_add_eq h6
  refine F.aux104 T y y' _ ⟨hr, sub_nonneg.1 ha⟩ fun v => ?_
  rw [F.eqDist, F.eqDist, F.eqDist, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show y v - ((1 - r) • y v + r • y' v) = r • (y v - y' v) by module,
    show (1 - r) • y v + r • y' v - y' v = (1 - r) • (y v - y' v) by module, norm_smul, norm_smul,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg ha]
  exact ⟨rfl, rfl⟩

theorem eq_gt_add_eq2 (x : Struct33 Plane) (c : Plane) : F.val { x with y := fun v => x.y v + c } = F.val x := by
  have hconv : ConvexOn ℝ Set.univ fun c : Plane => F.val (defSumLogStruct x.T fun v => x.y v + c) :=
    ⟨convex_univ, fun p _ q _ a r ha hr h6 => by
      have h := (F.plane_eq_gt_defSum x.T).2 (Set.mem_univ fun v => x.y v + p) (Set.mem_univ fun v => x.y v + q) ha hr h6
      have hy : (a • fun v => x.y v + p) + (r • fun v => x.y v + q) = fun v => x.y v + (a • p + r • q) := by
        obtain rfl : a = 1 - r := eq_sub_of_add_eq h6
        funext v
        simp only [Pi.add_apply, Pi.smul_apply]
        module
      rwa [hy] at h⟩
  have hbdd : ∀ c : Plane, F.val (defSumLogStruct x.T fun v => x.y v + c) ≤ (∑ v, ‖x.y v‖) * x.sumLogCard := fun c =>
    F.le_mul13 (x := defSumLogStruct x.T fun v => x.y v + c) x.existsFinset_sumLog c (sum_nonneg fun _ _ => norm_nonneg _) fun v => by
      rw [F.eqDist, dist_comm, dist_add_self_left]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  simpa using le_antisymm (le37 hconv hbdd c 0) (le37 hconv hbdd 0 c)

theorem continuous_flat_eq_gt (x : Struct33 Plane) : Continuous fun G : Flat => G.val x :=
  (continuous_apply x).comp continuous_induced_dom

theorem compactSpace_flat : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hF, -⟩ := ImpZeroImp.aux232 𝒰 (fun G : Flat => G.toImpZeroImp) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.eqDist p q).le⟩
  have h9 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (ImpZeroImp.tendsto_eq_gt7 hF p q) (tendsto_const_nhds.congr fun G => (G.eqDist p q).symm)
  refine ⟨⟨F, h9⟩, Set.mem_univ _, ?_⟩
  rw [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]
  exact hF

instance : CompactSpace Flat := compactSpace_flat

theorem struct_of_exists_flat2 (f : Plane → Plane) {c : ℝ} (hc : 0 < c) (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : Struct33 Plane, c * G.val x = (F.pullback f).val x) ∧ ∀ O, F.Struct19 O → G.Struct19 O :=
  ⟨⟨(F.pullback f).rescaleBy c⁻¹ (inv_nonneg.2 hc.le), fun p q => by
      rw [ImpZeroImp.rescaleBy_eq_mul5, ImpZeroImp.pullback_eq, F.eqDist, hf, inv_mul_cancel_left₀ hc.ne']⟩,
    fun _ => mul_inv_cancel_left₀ hc.ne' _, fun _ hO => ImpZeroImp.Struct19.rescaleBy (ImpZeroImp.Struct19.pullback hO f) _ (inv_nonneg.2 hc.le)⟩

theorem struct_of_exists_flat : ∃ G : Flat, G.Pred35 ∧ G.Pred2 F.toImpZeroImp ∧ ∀ O, F.Struct19 O → G.Struct19 O := by
  obtain ⟨G, h1, h2, h3⟩ := F.toImpZeroImp.le_eq_gt_add id Set.univ convex_univ 0 univ_mem fun p _ q _ => F.eqDist p q
  exact ⟨G, h1, fun x => by simpa using h3 x fun _ => trivial, h2⟩

end Flat

theorem isClosed_flat_abs_struct (O : MemSetImp) : IsClosed {F : Flat | F.Struct19 O} := by
  refine isClosed_of_closure_subset fun F hF V X Y _ _ _ _ S T y hS hT hS0 h9 H => ?_
  have hsub : {G : Flat | G.Struct19 O} ⊆ {G | G.val (defSumLogStruct S y) ≤ G.val (defSumLogStruct T y)} := fun G hG => hG S T y hS hT hS0 h9 H
  exact closure_minimal hsub (isClosed_le (Flat.continuous_flat_eq_gt _) (Flat.continuous_flat_eq_gt _)) hF

theorem isClosed_flat_abs_pred : IsClosed {F : Flat | F.Pred35} := by
  refine isClosed_of_closure_subset fun F hF x t ht => ?_
  have hsub : {G : Flat | G.Pred35} ⊆ {G | G.val { x with y := fun v => t • x.y v } = t * G.val x} :=
    fun G hG => hG x t ht
  exact closure_minimal hsub (isClosed_eq (Flat.continuous_flat_eq_gt _) ((Flat.continuous_flat_eq_gt x).const_mul t)) hF

private theorem isClosed_flat_abs_pred_tov412880 (F : Flat) : IsClosed {G : Flat | G.Pred2 F.toImpZeroImp} := by
  simp only [ImpZeroImp.Pred2, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.continuous_flat_eq_gt x) continuous_const

theorem eq_of_exists_mem {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.Pred2 F.toImpZeroImp → G = F := by
  let _ : Preorder Flat := Preorder.lift fun F => OrderDual.toDual F.val
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c hc hchain G₀ hG₀ => by
    have : Nonempty c := ⟨⟨G₀, hG₀⟩⟩
    have h8 : ∀ G : c, IsClosed (K ∩ {G' : Flat | G'.Pred2 G.1.toImpZeroImp}) := fun G => hK.inter (isClosed_flat_abs_pred_tov412880 _)
    obtain ⟨B, hB⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun G : c => K ∩ {G' : Flat | G'.Pred2 G.1.toImpZeroImp})
      (fun G G' : c => by
        obtain ⟨G'', hG'', h₁, h₂⟩ := hchain.directedOn G G.2 G' G'.2
        exact ⟨⟨G'', hG''⟩, fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₁ x)⟩,
          fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₂ x)⟩⟩)
      (fun G => ⟨G.1, hc G.2, fun _ => le_rfl⟩) (fun G => (h8 G).isCompact) h8
    rw [Set.mem_iInter] at hB
    exact ⟨B, (hB ⟨G₀, hG₀⟩).1, fun G hG => (hB ⟨G, hG⟩).2⟩) F₀ hF₀
  exact ⟨F, hF.1, fun G hG h9 => Flat.ext (funext fun x => le_antisymm (h9 x) (hF.2 hG h9 x))⟩

private theorem pred_tov412880 {F G : Flat} (hF : F.Pred35) (hG : G.Pred35)
    (h : ∀ l : Struct33 Plane, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.Pred2 F.toImpZeroImp := fun x => by
  have hR : 0 < 1 + ∑ v, ‖x.y v‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ v, ‖x.y v‖)⁻¹ • x.y v } fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_one₀ hR]
    exact (single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [hF x _ (inv_nonneg.2 hR.le), hG x _ (inv_nonneg.2 hR.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hR)

theorem SetFlatClosed.sub_le_of_exists_list (C : SetFlatClosed) (x : Struct33 Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (Struct33 Plane)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  let I := {i : List (Struct33 Plane) × ℝ // (∀ l ∈ i.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < i.2}
  let t : I → Set Flat := fun i => {G | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  have h8 : ∀ i, IsClosed (t i) := fun i => by
    simp only [t, Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.continuous_flat_eq_gt l) continuous_const
  have hdir : Directed (· ⊇ ·) t := fun i j =>
    ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2), List.forall_mem_append.2 ⟨i.2.1, j.2.1⟩, lt_min i.2.2 j.2.2⟩,
      fun _ hG l hl => (hG l (List.mem_append_left _ hl)).trans (add_le_add le_rfl (min_le_left ..)),
      fun _ hG l hl => (hG l (List.mem_append_right _ hl)).trans (add_le_add le_rfl (min_le_right ..))⟩
  have h9 : IsClosed (C.K ∩ {G | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.continuous_flat_eq_gt x) continuous_const)
  obtain ⟨i, hi⟩ := h9.isCompact.elim_directed_family_closed t h8 (Set.disjoint_left.2 fun G hG x2 => by
    obtain rfl := C.minimal G hG.1 (pred_tov412880 (C.fn14 _ C.mem) (C.fn14 G hG.1) fun l hl =>
      le_of_forall_pos_le_add fun δ hδ =>
        Set.mem_iInter.1 x2 ⟨([l], δ), List.forall_mem_singleton.2 hl, hδ⟩ l (List.mem_singleton_self l))
    exact (sub_lt_self _ hε).not_ge hG.2) hdir
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => le_of_not_ge fun hx => Set.disjoint_left.1 hi ⟨hG, hx⟩ h⟩

end CoreLib
