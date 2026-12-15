module

public import Arithmetic.CoreLib.FintypeDecidableEqFintypeImpImpCoordIdx

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

namespace FinsetImpPos
variable (W : FinsetImpPos) {ρ κ ρ' κ' : Type}

theorem eqEq_isTame {x : VarPath CoordIdx} (h : x.IsTame) : (W.eqEq17 x).IsTame := let ⟨_, h⟩ := h; ⟨_, W.eqEq_tame h⟩

theorem eqGt_eqEq_andAnd_isTame [DecidableEq ρ] {s : ImpImp4 CoordIdx ρ κ} (h : s.AndAnd VarPath.IsTame) :
    (s.eqGtDefDefRescaleImpImp W.eqEq17).AndAnd VarPath.IsTame := ⟨fun i => W.eqEq_isTame (h.1 i), h.2⟩

theorem eqGt_eqEq_eq_eqGt (s : ImpImp4 CoordIdx ρ κ) (u : Matrix ρ κ' ℤ) (s' : ImpImp4 CoordIdx ρ' κ') :
    (s.fn246 u s').eqGtDefDefRescaleImpImp W.eqEq17 = (s.eqGtDefDefRescaleImpImp W.eqEq17).fn246 u (s'.eqGtDefDefRescaleImpImp W.eqEq17) := by
  simp only [ImpImp4.fn246, ImpImp4.eqGtDefDefRescaleImpImp, ImpImp4.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem paired_eqGt_eqEq_eq (x x' : VarPath CoordIdx) (ϑ : ℝ) :
    (ImpImp4.paired x x' ϑ).eqGtDefDefRescaleImpImp W.eqEq17 = ImpImp4.paired (W.eqEq17 x) (W.eqEq17 x') ϑ := by
  simp only [ImpImp4.paired, ImpImp4.eqGtDefDefRescaleImpImp, apply_ite W.eqEq17]

theorem rescaleBy_eqGt_eqEq_eq (s : ImpImp4 CoordIdx ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.rescaleBy ξ).eqGtDefDefRescaleImpImp W.eqEq17 = (s.eqGtDefDefRescaleImpImp W.eqEq17).rescaleBy ξ := by
  simp only [ImpImp4.rescaleBy, ImpImp4.eqGtDefDefRescaleImpImp, W.eqEq_rescaleBy_eq_eqEq hξ]

theorem isRenaming_and_eqGt_move [DecidableEq ρ] [Fintype κ] {s : ImpImp4 CoordIdx ρ κ} (hs : s.AndAnd VarPath.IsTame)
    {g : Equiv.Perm (Sample CoordIdx)} (hg : IsRenaming g) : ∃ g', IsRenaming g' ∧
      (s.eqGtDefDefRescaleImpImp (VarPath.move g)).eqGtDefDefRescaleImpImp W.eqEq17 = (s.eqGtDefDefRescaleImpImp W.eqEq17).eqGtDefDefRescaleImpImp (VarPath.move g') := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', hI'⟩ := VarPath.and10 s.x hs.1
  obtain ⟨g', hg', e⟩ := W.eq421 (hI.mono (Finset.subset_union_left (s₂ := I')))
  refine ⟨g', hg', ?_⟩
  simp only [ImpImp4.eqGtDefDefRescaleImpImp, fun i => e _ ((hI' i).tame2 Finset.subset_union_right)]

theorem eqGt_eq_gt_add_eqGt_eqEq_eq {s : ImpImp4 CoordIdx ρ κ} {I I' : Finset CoordIdx} {x' : VarPath CoordIdx} (hs : s.Supported I) (hx' : x'.Tame I')
    (hd : Disjoint I I') :
    (s.eqGtDefDefRescaleImpImp fun x => x.add x').eqGtDefDefRescaleImpImp W.eqEq17 = (s.eqGtDefDefRescaleImpImp W.eqEq17).eqGtDefDefRescaleImpImp fun x => x.add (W.eqEq17 x') := by
  simp only [ImpImp4.eqGtDefDefRescaleImpImp, fun i => W.eqEq_add_eq_eqEq (hs i) hx' hd]
end FinsetImpPos

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : VarPath CoordIdx → Prop}

private theorem aux_andAnd {s : ImpImp4 CoordIdx ρ κ} {s' : ImpImp4 CoordIdx ρ' κ'} (h : s.AndAnd Q) (h' : s'.AndAnd Q) :
    (s.aux16 s').AndAnd Q := by
  refine ⟨fun i => by cases i; exacts [h.1 _, h'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [ImpImp4.aux16, ImpImp4.fn246, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [ImpImp4.aux16, ImpImp4.fn246, hi]⟩

private theorem andAnd {x : ρ → VarPath CoordIdx} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (ImpImp4.fn264 x β).AndAnd Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
end Valid

structure TendstoFintypeDecidableEq2 {I : Type*} (l : Filter I) (W : I → FinsetImpPos) (f f' : ImpImpImpStructure CoordIdx) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 CoordIdx ρ κ), s.AndAnd VarPath.IsTame →
    Tendsto (fun i => f (s.eqGtDefDefRescaleImpImp (W i).eqEq17)) l (𝓝 (f' s))

namespace TendstoFintypeDecidableEq2
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → FinsetImpPos} {f f' : ImpImpImpStructure CoordIdx} (lim : TendstoFintypeDecidableEq2 l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : ImpImp4 CoordIdx ρ κ} {s' : ImpImp4 CoordIdx ρ' κ'} (hs : s.AndAnd VarPath.IsTame) (hs' : s'.AndAnd VarPath.IsTame)
    (h : ∀ i, f (s.eqGtDefDefRescaleImpImp (W i).eqEq17) = f (s'.eqGtDefDefRescaleImpImp (W i).eqEq17)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : ImpImp4 CoordIdx ρ κ} {s' : ImpImp4 CoordIdx ρ' κ'} (hs : s.AndAnd VarPath.IsTame) (hs' : s'.AndAnd VarPath.IsTame)
    (h : ∀ i, f (s.eqGtDefDefRescaleImpImp (W i).eqEq17) ≤ f (s'.eqGtDefDefRescaleImpImp (W i).eqEq17)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem field133 (h : Struct52 VarPath.IsTame f) : Struct52 VarPath.IsTame f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (aux_andAnd hs hs')).congr fun i => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [ImpImp4.aux16, FinsetImpPos.eqGt_eqEq_eq_eqGt]
    exact h.add _ _ ((W i).eqGt_eqEq_andAnd_isTame hs) ((W i).eqGt_eqEq_andAnd_isTame hs')
  diag x β hx := tendsto_nhds_unique
    ((lim.tendsto _ (andAnd hx β)).congr fun i => h.diag _ β fun j => (W i).eqEq_isTame (hx j)) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' fn94 hq := lim.le hs' hs fun i =>
    h.mono _ _ p p' q ((W i).eqGt_eqEq_andAnd_isTame hs) ((W i).eqGt_eqEq_andAnd_isTame hs') e e' fn94 fun k k' hk =>
      ⟨congrArg (W i).eqEq17 (hq k k' hk).1, (hq k k' hk).2⟩
  fn103 s u s' hs hs' hb := lim.le (aux_andAnd hs hs') hb fun i => by
    have valid := (W i).eqGt_eqEq_andAnd_isTame hb
    rw [FinsetImpPos.eqGt_eqEq_eq_eqGt] at valid
    rw [ImpImp4.aux16, FinsetImpPos.eqGt_eqEq_eq_eqGt, FinsetImpPos.eqGt_eqEq_eq_eqGt]
    exact h.fn103 _ u _ ((W i).eqGt_eqEq_andAnd_isTame hs) ((W i).eqGt_eqEq_andAnd_isTame hs') valid
  move s g hs hg := lim.eq ⟨fun k => (hs.1 k).move hg, hs.2⟩ hs fun i => by
    obtain ⟨g', hg', e⟩ := (W i).isRenaming_and_eqGt_move hs hg
    rw [e, h.move _ g' ((W i).eqGt_eqEq_andAnd_isTame hs) hg']
  context s A A' x' hs on hx' field137 hd := lim.eq ⟨fun k => ⟨_, (on k).add field137 hd⟩, hs.2⟩ hs fun i => by
    rw [(W i).eqGt_eq_gt_add_eqGt_eqEq_eq on field137 hd]
    exact h.context _ _ _ _ ((W i).eqGt_eqEq_andAnd_isTame hs) (fun k => (W i).eqEq_tame (on k)) ((W i).eqEq_isTame hx')
      ((W i).eqEq_tame field137) ((W i).disjoint_oneEq2 hd)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.defRescaleByImpImp fun k => s.β k + c) hs).congr fun i => h.raise _ c ((W i).eqGt_eqEq_andAnd_isTame hs))
    ((lim.tendsto s hs).add_const _)

theorem rescaleBy {Δ : ℕ → ImpImpImpStructure CoordIdx} (h : StructUnitFintype VarPath.IsTame f Δ) (s : ImpImp4 CoordIdx ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.AndAnd VarPath.IsTame) : f' (s.rescaleBy ξ) = ξ * f' s := by
  have valid : (s.rescaleBy ξ).AndAnd VarPath.IsTame := ⟨fun k => plusImp_isTame_varPath_imp.scale (hs.1 k) hξ, hs.2⟩
  refine tendsto_nhds_unique ((lim.tendsto _ valid).congr fun i => ?_) ((lim.tendsto s hs).const_mul ξ)
  rw [(W i).rescaleBy_eqGt_eqEq_eq s hξ]
  exact h.scale _ ξ hξ ((W i).eqGt_eqEq_andAnd_isTame hs)

theorem convexOn_univ_eq_gt_defRescale {Δ : ℕ → ImpImpImpStructure CoordIdx} (h : StructUnitFintype VarPath.IsTame f Δ) (s : ImpImp4 CoordIdx ρ κ) (hs : s.AndAnd VarPath.IsTame) :
    ConvexOn ℝ Set.univ fun β => f' (s.defRescaleByImpImp β) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (lim.tendsto (s.defRescaleByImpImp _) hs)
    (((lim.tendsto (s.defRescaleByImpImp β) hs).const_smul a).add ((lim.tendsto (s.defRescaleByImpImp β') hs).const_smul b))
    fun i => (h.convex _ ((W i).eqGt_eqEq_andAnd_isTame hs)).2 trivial trivial ha hb hab

theorem struct4 {Δ Δ' : ℕ → ImpImpImpStructure CoordIdx} (h : Struct16 VarPath.IsTame f Δ)
    (h6 : ∀ ℓ : ℕ, ℓ.Prime → TendstoFintypeDecidableEq2 l W (Δ ℓ) (Δ' ℓ)) : Struct16 VarPath.IsTame f' Δ' where
  field133 ℓ hℓ := (h6 ℓ hℓ).field133 (h.field133 ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (h6 ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).eqGt_eqEq_andAnd_isTame hs) ((W i).eqGt_eqEq_andAnd_isTame hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((h6 ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).eqGt_eqEq_andAnd_isTame hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, impImp, fn224⟩ := add_sum_mul_sub_le_and_nonnegZero l s.v s.β
      (fun i β => f ((s.defRescaleByImpImp β).eqGtDefDefRescaleImpImp (W i).eqEq17)) (fun β => f' (s.defRescaleByImpImp β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.eqGtDefDefRescaleImpImp (W i).eqEq17) - Δ ℓ (s.eqGtDefDefRescaleImpImp (W i).eqEq17)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.defRescaleByImpImp β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((h6 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).eqGt_eqEq_andAnd_isTame hs) P hP)
    exact ⟨sh, w, share, impImp, fn224.trans (le_add_of_nonneg_right hε.le)⟩
end TendstoFintypeDecidableEq2

namespace CoordIdxImpCoordIdx
variable (P : CoordIdxImpCoordIdx) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem eqGt_eqEq_le {s : ImpImp4 CoordIdx ρ κ} (hs : s.AndAnd VarPath.IsTame) :
    ∃ C, ∀ W : FinsetImpPos, P.J (s.eqGtDefDefRescaleImpImp W.eqEq17) ≤ C := by
  refine ⟨fn254 s.v (fun _ => (0 : P.M.F)) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have subLe := abs_sub_abs_le_sum_dist P.rep.mass hs.2 (fun i => P.F (W.eqEq17 (s.x i))) (fun _ => 0) s.β
  have norm : ∀ i, dist (P.F (W.eqEq17 (s.x i))) 0 = (s.x i).norm := fun i =>
    (P.rep.average_eq2 plusImp_isTame_varPath_imp P.model (W.eqEq_isTame (hs.1 i))).2.trans (W.eqEq_norm_eq_norm (hs.1 i))
  rw [← P.rep.deg _ (W.eqGt_eqEq_andAnd_isTame hs), finiteEq_eq_gt]
  simp only [norm] at subLe
  exact sub_le_iff_le_add'.1 (le_of_abs_le subLe)

theorem abs_eqGt_eqEq_abs {f : ImpImpImpStructure CoordIdx} (hf : FintypeDecidableEqFintype VarPath.IsTame P.J f) {s : ImpImp4 CoordIdx ρ κ}
    (hs : s.AndAnd VarPath.IsTame) : ∃ C, ∀ W : FinsetImpPos, |f (s.eqGtDefDefRescaleImpImp W.eqEq17)| ≤ C := by
  obtain ⟨C, hC⟩ := P.eqGt_eqEq_le hs
  choose c hc using hs.2
  exact ⟨max |∑ j, s.β (c j)| |C|, fun W => abs_le_max_abs_abs (hf.field133.sum_le3 _ c (W.eqGt_eqEq_andAnd_isTame hs) hc)
    ((hf.le _ (W.eqGt_eqEq_andAnd_isTame hs)).trans (hC W))⟩

theorem tendstoFintype_eq_gt_eq {f : ImpImpImpStructure CoordIdx} (hf : FintypeDecidableEqFintype VarPath.IsTame P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → FinsetImpPos) : TendstoFintypeDecidableEq2 𝒰 W f fun s => fn139 𝒰 fun i => f (s.eqGtDefDefRescaleImpImp (W i).eqEq17) where
  tendsto _ hs :=
    let ⟨_, hC⟩ := P.abs_eqGt_eqEq_abs hf hs
    tendsto5 𝒰 (.of_forall fun i => hC (W i))
end CoordIdxImpCoordIdx

end CoreLib
