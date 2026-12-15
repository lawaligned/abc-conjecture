module

public import Arithmetic.CoreLib.Networks.EqOptionExistsMemAbbrev
public import Arithmetic.CoreLib.Networks.Paired
import Arithmetic.CoreLib.Networks.OneEqGtRescaleBySub

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

variable {D S C R : Type}

private theorem tendsto4 {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ} {g : D → ℝ} {a : ℝ}
    (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m))) (hg : Tendsto g 𝒟 (𝓝 a)) :
    Tendsto f (fn213 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U hU => filter_iff_filter.2 ?_
  filter_upwards [h, hg (hU.2.mem_nhds hU.1)] with m hm h6
  exact hm (hU.2.mem_nhds h6)

def rescaleByOneDiv {𝒜 : S → Type} (u : C → ∀ σ, LabelledNetwork (𝒜 σ)) (c : C) (z : ℕ × S) : LabelledNetwork (𝒜 z.2) :=
  (u c z.2).rescaleBy (1 / (z.1 + 1))

def ExistsLeDef (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, LabelledNetwork (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).field23 ≤ B

def ExistsMemIoc (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] (u : C → ∀ σ, LabelledNetwork (𝒜 σ))
    (t : R → ∀ σ, LabelledNetwork (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱, (paired 1 ((t k σ).rescaleBy η) ((u c σ).rescaleBy η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.Pred35) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, LabelledNetwork (𝒜 σ)} {t : R → ∀ σ, LabelledNetwork (𝒜 σ)}

private theorem tendsto_eq_gt : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) hyperfilterDefFinsetBit (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

theorem ExistsLeDef.tendstoEq_eq_gt_hyperfilterDef (h : ExistsLeDef (𝒱 : Filter S) u) :
    TendstoEqGt (A := fun z : ℕ × S => 𝒜 z.2) (fn213 hyperfilterDefFinsetBit 𝒱 : Filter (ℕ × S)) (rescaleByOneDiv u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have hlim : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1) * B) (fn213 hyperfilterDefFinsetBit 𝒱) (𝓝 0) :=
    tendsto4 (g := fun m : ℕ => (1 : ℝ) / (m + 1) * B) (.of_forall fun _ => tendsto_const_nhds)
      (by simpa only [zero_mul] using tendsto_eq_gt.mul_const B)
  refine squeeze_zero' (.of_forall fun _ => LabelledNetwork.zero_le_field2 _) (filter_iff_filter.2 (.of_forall fun m => ?_)) hlim
  filter_upwards [hB] with σ hσ
  have hδ : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
  exact ((u c σ).rescaleBy_field_eq_mul hδ).trans_le (mul_le_mul_of_nonneg_left hσ hδ)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem ExistsLeDef.le91 (h : ExistsLeDef (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).field23 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => B (c i)
  exact ⟨M, eventually_all.2 fun i => (hB (c i)).mono fun _ hσ => hσ.trans (hM i)⟩

private theorem ExistsMemIoc.le91 (h : ExistsMemIoc F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), ∀ k i,
      (paired 1 ((t (r k) σ).rescaleBy η) ((u (c i) σ).rescaleBy η)).ex F 1 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : κ × ι => B (c p.2) (r p.1)
  exact ⟨M, fun η hη => eventually_all.2 fun k => eventually_all.2 fun i =>
    (hB (c i) (r k) η hη).mono fun _ hσ => hσ.trans (hM (k, i))⟩

section Sec93
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (NSEqGtEq2.oneEqGtRescaleBySub (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ) (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem le213 (hu : ExistsLeDef (𝒱 : Filter S) u) (ht : ExistsLeDef (𝒱 : Filter S) t)
    (hb : ExistsMemIoc F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨x2, h6⟩ := hu.le91 fun i => (a i).c
  obtain ⟨field99, x3⟩ := ht.le91 fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.le91 (fun i => (a i).c) fun k => (b k).c
  exact ⟨_, fun η hη => (h6.and (x3.and (hB η hη))).mono fun σ ⟨h1, h2, h3⟩ =>
    NSEqGtEq2.oneEq_one_le_sum F _ _ _ _ m (R := max 0 (max x2 field99)) hη (le_max_left ..)
      (fun k => le_max_of_le_right (le_max_of_le_right (h2 k)))
      (fun i => le_max_of_le_right (le_max_of_le_left (h1 i))) h3⟩

private theorem mem_ioc_zero_one (hu : ExistsLeDef (𝒱 : Filter S) u) (ht : ExistsLeDef (𝒱 : Filter S) t)
    (hb : ExistsMemIoc F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧ Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := le213 b a m hu ht hb
  have h0 (η σ) : 0 ≤ val F u t b a m η σ := Network.zero_le14 ..
  have hG (η) (hη : η ∈ Set.Ioc (0 : ℝ) 1) : Tendsto (val F u t b a m η) 𝒱 (𝓝 (fn139 𝒱 (val F u t b a m η))) :=
    tendsto5 𝒱 ((hB η hη).mono fun σ hσ => (abs_of_nonneg (h0 η σ)).trans_le hσ)
  have hconv : ConvexOn ℝ (Set.Ioc 0 1) fun η => fn139 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p θ hp hθ h6 => ?_⟩
    obtain rfl : p = 1 - θ := eq_sub_of_add_eq h6
    exact le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hθ h6))
      (((hG x hx).const_mul (1 - θ)).add ((hG y hy).const_mul θ))
      fun σ => NSEqGtEq2.oneEq_one_sub_mul_add_mul_one F _ _ _ _ m x y ⟨hθ, sub_nonneg.1 hp⟩
  obtain ⟨L, hL⟩ := NSEqGtEq2.tendsto_gt_zero (B := B) hconv fun η hη =>
    ⟨ge_of_tendsto' (hG η hη) (h0 η), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem tendsto_eq_gt_eqGt_eq_gt_rescaleBy (hu : ExistsLeDef (𝒱 : Filter S) u) (ht : ExistsLeDef (𝒱 : Filter S) t)
    (hb : ExistsMemIoc F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (eqGt20 s (fun k => (rescaleByOneDiv t (b k).c z).up (-(s * (b k).h)))
        (fun i => (rescaleByOneDiv u (a i).c z).up (s * (a i).h)) m).ex F s) (fn213 hyperfilterDefFinsetBit 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := mem_ioc_zero_one b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) hyperfilterDefFinsetBit (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [zero_div] using tendsto_eq_gt.div_const s,
      .of_forall fun n => show (0 : ℝ) < 1 / (n + 1) / s by positivity⟩
  refine tendsto4 ?_ (hL.comp hη)
  filter_upwards [hη (Ioc_mem_nhdsGT one_pos)] with n hn
  exact (hG _ hn).congr fun σ => (NSEqGtEq2.eqGt_eq_gt_rescaleBy F _ _ _ _ m hF hs _).symm

end Sec93

include hF in
theorem struct_and_gt_zero (hu : ExistsLeDef (𝒱 : Filter S) u) (ht : ExistsLeDef (𝒱 : Filter S) t)
    (hb : ExistsMemIoc F (𝒱 : Filter S) u t) : ∃ r : FintypeImpTagNamespace C R, r.Struct55 ∧ ∀ s > (0 : ℝ),
      FintypeImpTag5 F (A := fun z : ℕ × S => 𝒜 z.2) (fn213 hyperfilterDefFinsetBit 𝒱 : Filter (ℕ × S)) s (rescaleByOneDiv u) (rescaleByOneDiv t) r := by
  have hδ (n : ℕ) : (1 : ℝ) / (n + 1) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)⟩
  have x2 (c k) : ∃ B : ℝ, ∀ᶠ z in (fn213 hyperfilterDefFinsetBit 𝒱 : Filter (ℕ × S)),
      (paired 1 (rescaleByOneDiv t k z) (rescaleByOneDiv u c z)).ex F 1 ≤ B := by
    obtain ⟨B, hB⟩ := hb c k
    refine ⟨B, filter_iff_filter.2 (.of_forall fun n => ?_)⟩
    filter_upwards [hB _ (hδ n)] with σ hσ
    exact hσ
  obtain ⟨r, hr, hshift⟩ := fintypeImp_and_struct2 F (𝒜 := fun z : ℕ × S => 𝒜 z.2) (fn213 hyperfilterDefFinsetBit 𝒱) one_pos (rescaleByOneDiv u) (rescaleByOneDiv t)
    hu.tendstoEq_eq_gt_hyperfilterDef ht.tendstoEq_eq_gt_hyperfilterDef x2
  refine ⟨r, hshift, fun s hs ι κ _ _ b a m => ?_⟩
  obtain ⟨L, hL⟩ := tendsto_eq_gt_eqGt_eq_gt_rescaleBy hF b a m hu ht hb
  rw [tendsto_nhds_unique (hr b a m) (hL 1 one_pos)]
  exact hL s hs

end CoreLib.Networks
