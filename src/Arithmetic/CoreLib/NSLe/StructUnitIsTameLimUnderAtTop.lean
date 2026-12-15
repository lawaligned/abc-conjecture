module

public import Arithmetic.CoreLib.NSLe.TendstoFintypeDecidableEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.NSLe
open VarPath MetricCone

variable {N : Type} [Alphabet N] [DecidableEq N] (m : FinSystemZeroMass N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {I : Finset N} {s : ImpImp4 N ρ κ}

theorem finiteEq_le_finiteEq2 (hs : s.AndAnd VarPath.PosPath) (on : s.Supported I) (η : ℝ≥0) :
    finiteEqOfFinite m.F (up η I s) ≤ finiteEqOfFinite m.F s := by
  have mean := (m.rep.average_eq2 plusImp_posPath_varPath_imp m.structUnit (posPath (I := I) le_rfl)).1
  have h6 := antitone_ge_zero_eq m.mass hs.2 mean (fun i => m.F (s.x i)) s.β (zero_le (a := η))
  simp only [MetricCone.zero_ge_zero_smul, zero_eq10, ← fun i => m.lift_eq_smul_ofCoords (hs.1 i) (on i)] at h6
  rwa [finiteEq_eq_gt, finiteEq_eq_gt]

structure Le2 (r3 : ℝ) (I : Finset N) {κ : Type} (x : κ → VarPath N) : Prop where
  nonneg : 0 ≤ r3
  on : ∀ i, (x i).Tame I
  chain : ∀ ϱ, r3 ≤ ϱ → ∀ i, ((x i).lift ϱ I).PosPath

theorem aux417 {κ : Type} [Finite κ] {x : κ → VarPath N} (on : ∀ i, (x i).Tame I) : ∃ r3, Le2 r3 I x :=
  let ⟨r3, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (on i).lift_posPath))
  ⟨r3, (h r3 le_rfl).1, on, fun ϱ h8 => (h ϱ h8).2⟩

theorem antitoneOn_eq_gt_finiteEq {r3 : ℝ} (h : Le2 r3 I s.x) (fn94 : ExistsEqOne s.v) :
    AntitoneOn (fun ϱ => finiteEqOfFinite m.F (up ϱ I s)) (Set.Ici r3) := fun ϱ h8 σ _ le => by
  have h6 := finiteEq_le_finiteEq2 m (s := up ϱ I s) ⟨h.chain ϱ h8, fn94⟩ (fun i => (h.on i).lift (h.nonneg.trans h8))
    (σ - ϱ).toNNReal
  simpa only [ImpImp4.eqGtDefDefRescaleImpImp, fun i => (h.on i).lift_eq_lift_add, Real.coe_toNNReal _ (sub_nonneg.2 le), add_sub_cancel]
    using h6

variable {m} {f : ImpImpImpStructure N}

theorem mem_icc (hf : FintypeDecidableEqFintype VarPath.PosPath (finiteEqOfFinite m.F) f) {r3 : ℝ} (h : Le2 r3 I s.x) (fn94 : ExistsEqOne s.v) :
    ∃ a b, ∀ ϱ, r3 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using id fn94
  refine ⟨∑ j, s.β (c j), finiteEqOfFinite m.F (up r3 I s), fun ϱ h8 => ?_⟩
  have valid : (up ϱ I s).AndAnd VarPath.PosPath := ⟨h.chain ϱ h8, fn94⟩
  exact ⟨hf.field133.sum_le3 _ c valid hc,
    (hf.le _ valid).trans (antitoneOn_eq_gt_finiteEq m h fn94 Set.self_mem_Ici h8 h8)⟩

theorem tendstoFintype_atTop_finiteEq_limUnder (m : FinSystemZeroMass N) : TendstoFintypeDecidableEq atTop (finiteEqOfFinite m.F) (limUnderEqGt atTop (finiteEqOfFinite m.F)) := by
  refine tendstoFintype_limUnder2 le_rfl m.structUnit.field133 fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨r3, h⟩ := aux417 on
  obtain ⟨a, b, le_le⟩ := mem_icc m.structUnit.mul_one_mul h hs.2
  have anti : Antitone fun ϱ => finiteEqOfFinite m.F (up (max ϱ r3) I s) := fun ϱ σ le =>
    antitoneOn_eq_gt_finiteEq m h hs.2 (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ le)
  refine ⟨_, (tendsto_atTop_ciInf anti ⟨a, Set.forall_mem_range.2 fun ϱ => ?_⟩).congr' ?_⟩
  · exact (le_le _ (le_max_right _ _)).1
  · filter_upwards [eventually_ge_atTop r3] with ϱ h8
    rw [max_eq_left h8]

theorem tendstoFintype_limUnder3 (hf : FintypeDecidableEqFintype VarPath.PosPath (finiteEqOfFinite m.F) f) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    TendstoFintypeDecidableEq 𝒰 f (limUnderEqGt 𝒰 f) := by
  refine tendstoFintype_limUnder2 h𝒰 hf.field133 fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨r3, h⟩ := aux417 on
  obtain ⟨a, b, le_le⟩ := mem_icc hf h hs.2
  exact ⟨_, tendsto5 𝒰 (h𝒰 ((eventually_ge_atTop r3).mono fun ϱ h8 =>
    abs_le_max_abs_abs (le_le ϱ h8).1 (le_le ϱ h8).2))⟩

namespace TendstoFintypeDecidableEq
variable {J J' : ImpImpImpStructure N} {Δ : ℕ → ImpImpImpStructure N} (lim : TendstoFintypeDecidableEq atTop J J') (h : StructUnitFintype VarPath.PosPath J Δ)
include lim h

theorem rescaleBy {ξ : ℝ} (hξ : 0 < ξ) (hs : s.AndAnd IsTame) : J' (s.rescaleBy ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := aux258 hs
  have field35 := (lim.tendsto (s := s.rescaleBy ξ) ⟨fun i => plusImp_isTame_varPath_imp.scale (hs.1 i) hξ, hs.2⟩
    fun i => (on i).rescaleBy hξ).comp (tendsto_id.const_mul_atTop hξ)
  refine tendsto_nhds_unique (field35.congr' ((andAnd_posPath hs on).mono fun ϱ valid => ?_))
    ((lim.tendsto hs on).const_mul ξ)
  rw [← h.scale _ ξ hξ valid]
  simp only [Function.comp_apply, id, ImpImp4.rescaleBy, ImpImp4.eqGtDefDefRescaleImpImp, lift_rescaleBy_eq_rescaleBy hξ]

theorem convexOn_univ_eq_gt_defRescale (hs : s.AndAnd IsTame) : ConvexOn ℝ Set.univ fun β => J' (s.defRescaleByImpImp β) := by
  obtain ⟨I, on⟩ := aux258 hs
  have defSumLogStruct := fun β => lim.tendsto (s := s.defRescaleByImpImp β) hs on
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (defSumLogStruct _) (((defSumLogStruct β).const_smul a).add ((defSumLogStruct β').const_smul b))
    ((andAnd_posPath hs on).mono fun _ valid => (h.convex _ valid).2 trivial trivial ha hb hab)

theorem paired {x x' : VarPath N} (hc : TameAndTame I x x') (ϑ : ℝ) :
    J' (ImpImp4.paired x x' ϑ) = ϑ + integralMaxMul (distOn I x x') ϑ := by
  refine tendsto_nhds_unique ((lim.tendsto (paired_andAnd ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (paired_supported hc.1 hc.2.1 ϑ)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [hc.1.lift_posPath, hc.2.1.lift_posPath, eventually_ge_atTop 0] with ϱ ch ch' h8
  rw [paired_eq_paired_lift, h.pair I _ _ ϑ ch ch' (hc.lift h8).1, (hc.lift h8).2]
end TendstoFintypeDecidableEq

theorem structUnit_isTame_limUnder_atTop (m : FinSystemZeroMass N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    StructUnitFintype IsTame (limUnderEqGt atTop (finiteEqOfFinite m.F)) fun ℓ => limUnderEqGt 𝒰 (m.Δ ℓ) :=
  have lim := tendstoFintype_atTop_finiteEq_limUnder m
  have t3 : TendstoFintypeDecidableEq 𝒰 (finiteEqOfFinite m.F) (limUnderEqGt atTop (finiteEqOfFinite m.F)) :=
    ⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩
  { field133 := lim.field133 le_rfl m.structUnit.field133
    struct4 := t3.struct4 h𝒰 m.struct4 fun _ hℓ => tendstoFintype_limUnder3 (m.structUnit.fintypeDecidable47 hℓ) h𝒰
    unit := fun _ i q hq => lim.eqEqEq2 le_rfl fun s => m.structUnit.unit s i q hq
    scale := fun _ _ hξ hs => lim.rescaleBy m.structUnit hξ hs
    convex := fun _ hs => lim.convexOn_univ_eq_gt_defRescale m.structUnit hs
    pair := fun _ _ _ ϑ _ _ hc => lim.paired m.structUnit hc ϑ }

end CoreLib.NSLe
