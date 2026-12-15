module

public import Arithmetic.CoreLib.NSStruct.LimUnderAtTopEq
import Arithmetic.CoreLib.Struct.OneOneEqPairedSub

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace CoreLib.NSStruct2
open VarPath

variable {ρ κ ρ' κ' : Type}

def eqGtPull (k : ℕ) (s : ImpImp4 CoordIdx ρ κ) : ImpImp4 BitIdx ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem eqGt_andAnd_posPath [DecidableEq ρ] {s : ImpImp4 CoordIdx ρ κ} (h : s.AndAnd VarPath.PosPath) (k : ℕ) :
    (eqGtPull k s).AndAnd VarPath.PosPath :=
  ⟨fun i => pull_posPath (h.1 i) k, h.2⟩

theorem eqGt_eq_eqGt7 (k : ℕ) (s : ImpImp4 CoordIdx ρ κ) (u : Matrix ρ κ' ℤ) (s' : ImpImp4 CoordIdx ρ' κ') :
    eqGtPull k (s.fn246 u s') = (eqGtPull k s).fn246 u (eqGtPull k s') := by
  simp only [ImpImp4.fn246, eqGtPull, ImpImp4.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : FinSystemZeroMass BitIdx}
  {f : ImpImpImpStructure BitIdx} {f' : ImpImpImpStructure CoordIdx}

theorem dist_le_sum_dist (hf : FintypeDecidableEqFintype VarPath.PosPath (finiteEqOfFinite m.F) f) {v : Matrix ρ κ ℤ} (fn94 : ExistsEqOne v)
    {x x' : κ → VarPath BitIdx} (hx : ∀ i, (x i).PosPath) (hx' : ∀ i, (x' i).PosPath) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have fn230 : ∀ {x x' : κ → VarPath BitIdx}, (∀ i, (x i).PosPath) → (∀ i, (x' i).PosPath) →
      f ⟨v, x, β⟩ - f ⟨v, x', β⟩ ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := fun hx hx' =>
    (hf.le245 plusImp_posPath_varPath_imp m.structUnit ⟨v, _, β⟩ _ ⟨hx, fn94⟩ hx').trans (Finset.sum_le_sum fun i _ =>
      m.rep.paired_le2 plusImp_posPath_varPath_imp m.structUnit (hx i) (hx' i))
  exact abs_sub_le_iff.2 ⟨fn230 hx hx', by simpa only [dist_comm] using fn230 hx' hx⟩

structure TendstoFintypeDecidableEqFintypeImpImp (f : ImpImpImpStructure BitIdx) (f' : ImpImpImpStructure CoordIdx) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 CoordIdx ρ κ), s.AndAnd VarPath.PosPath →
    Tendsto (fun k => f (eqGtPull k s)) atTop (𝓝 (f' s))

def limUnderAtTopEqGtTheorem (f : ImpImpImpStructure BitIdx) : ImpImpImpStructure CoordIdx := fun s => limUnder atTop fun k => f (eqGtPull k s)

theorem tendstoFintype_limUnder (hf : FintypeDecidableEqFintype VarPath.PosPath (finiteEqOfFinite m.F) f) : TendstoFintypeDecidableEqFintypeImpImp f (limUnderAtTopEqGtTheorem f) where
  tendsto s hs := by
    refine CauchySeq.tendsto_limUnder (cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun p => dist_le_sum_dist hf hs.2 (eqGt_andAnd_posPath hs p.1).1 (eqGt_andAnd_posPath hs p.2).1 s.β) ?_))
    simpa [eqGtPull] using tendsto_finsetSum Finset.univ fun i _ =>
      cauchySeq_iff_tendsto_dist_atTop_0.1 (m.cauchySeq_eq_gt_pull (hs.1 i))

theorem tendstoFintype_finiteEq_limUnder (m : FinSystemZeroMass BitIdx) : TendstoFintypeDecidableEqFintypeImpImp (finiteEqOfFinite m.F) (finiteEqOfFinite (limUnderAtTopEq m)) where
  tendsto s hs := by
    simp only [finiteEq_eq_gt]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => abs_sub_abs_le_sum_dist m.mass hs.2 _ _ s.β) ?_)
    simpa [eqGtPull] using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_iff_dist_tendsto_zero.1 (tendsto_eq_gt_pull_atTop_limUnder m (hs.1 i))

namespace TendstoFintypeDecidableEqFintypeImpImp
variable (lim : TendstoFintypeDecidableEqFintypeImpImp f f')
include lim

theorem eq {s : ImpImp4 CoordIdx ρ κ} {s' : ImpImp4 CoordIdx ρ' κ'} (hs : s.AndAnd VarPath.PosPath) (hs' : s'.AndAnd VarPath.PosPath)
    (h : ∀ k, f (eqGtPull k s) = f (eqGtPull k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : ImpImp4 CoordIdx ρ κ} {s' : ImpImp4 CoordIdx ρ' κ'} (hs : s.AndAnd VarPath.PosPath) (hs' : s'.AndAnd VarPath.PosPath)
    (h : ∀ k, f (eqGtPull k s) ≤ f (eqGtPull k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem move (hf : FintypeDecidableEqFintype VarPath.PosPath (finiteEqOfFinite m.F) f) (s : ImpImp4 CoordIdx ρ κ) (g : Equiv.Perm (Sample CoordIdx))
    (hs : s.AndAnd VarPath.PosPath) (hg : IsRenaming g) : f' (s.eqGtDefDefRescaleImpImp (VarPath.move g)) = f' s := by
  obtain ⟨h, eq_gt_eq_gt2, approx⟩ := perm_sample_bitIdx_isRenaming m hs.1 hg
  have valid : (s.eqGtDefDefRescaleImpImp (VarPath.move g)).AndAnd VarPath.PosPath := ⟨fun i => (approx i).chain, hs.2⟩
  refine tendsto_nhds_unique (((lim.tendsto _ valid).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun k => dist_le_sum_dist hf hs.2 (eqGt_andAnd_posPath valid k).1
      (fun i => plusImp_posPath_varPath_imp.move (pull_posPath (hs.1 i) k) (eq_gt_eq_gt2 k)) s.β) ?_)).congr
    fun k => hf.field133.move _ (h k) (eqGt_andAnd_posPath hs k) (eq_gt_eq_gt2 k)) (lim.tendsto s hs)
  simpa [eqGtPull, ImpImp4.eqGtDefDefRescaleImpImp] using tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_eq_gt_pull_atTop_limUnder m (approx i).chain).dist (approx i).tendsto

theorem field133 (hf : FintypeDecidableEqFintype VarPath.PosPath (finiteEqOfFinite m.F) f) : Struct52 VarPath.PosPath f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (hs.aux16 hs')).congr fun k => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [ImpImp4.aux16, eqGt_eq_eqGt7]
    exact hf.field133.add _ _ (eqGt_andAnd_posPath hs k) (eqGt_andAnd_posPath hs' k)
  diag x β hx := tendsto_nhds_unique ((lim.tendsto _ (ImpImp4.andAnd hx β)).congr fun k =>
    hf.field133.diag _ β fun j => pull_posPath (hx j) k) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' fn94 hq := lim.le hs' hs fun k =>
    hf.field133.mono _ _ p p' q (eqGt_andAnd_posPath hs k) (eqGt_andAnd_posPath hs' k) e e' fn94 fun i i' hi =>
      ⟨congrArg (pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  fn103 s u s' hs hs' hb := lim.le (hs.aux16 hs') hb fun k => by
    have valid := eqGt_andAnd_posPath hb k
    rw [eqGt_eq_eqGt7] at valid
    rw [ImpImp4.aux16, eqGt_eq_eqGt7, eqGt_eq_eqGt7]
    exact hf.field133.fn103 _ u _ (eqGt_andAnd_posPath hs k) (eqGt_andAnd_posPath hs' k) valid
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' field137 hd :=
    lim.eq ⟨fun i => plusImp_posPath_varPath_imp.add (hs.1 i) hx' (on i) field137 hd, hs.2⟩ hs fun k => by
      simpa only [eqGtPull, ImpImp4.eqGtDefDefRescaleImpImp, add_pull_eq_pull] using hf.field133.context _ _ _ _ (eqGt_andAnd_posPath hs k)
        (fun i => (pull_posPath_and_pull_tame k (hs.1 i) (on i)).2) (pull_posPath hx' k) (pull_posPath_and_pull_tame k hx' field137).2 (disjoint6 k hd k)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.defRescaleByImpImp fun i => s.β i + c) hs).congr fun k => hf.field133.raise _ c (eqGt_andAnd_posPath hs k))
    ((lim.tendsto s hs).add_const _)
end TendstoFintypeDecidableEqFintypeImpImp

theorem struct_posPath_finiteEq_limUnder (m : FinSystemZeroMass BitIdx) : Struct16 VarPath.PosPath (finiteEqOfFinite (limUnderAtTopEq m)) fun ℓ => limUnderAtTopEqGtTheorem (m.Δ ℓ) :=
  have lim := tendstoFintype_finiteEq_limUnder m
  have h6 : ∀ ℓ : ℕ, ℓ.Prime → TendstoFintypeDecidableEqFintypeImpImp (m.Δ ℓ) (limUnderAtTopEqGtTheorem (m.Δ ℓ)) :=
    fun _ hℓ => tendstoFintype_limUnder (m.structUnit.fintypeDecidable47 hℓ)
  { field133 := fun ℓ hℓ => (h6 ℓ hℓ).field133 (m.structUnit.fintypeDecidable47 hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (h6 ℓ hℓ).eq hs' hs fun k =>
      m.struct4.prime ℓ hℓ _ i (eqGt_andAnd_posPath hs k) (eqGt_andAnd_posPath hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((h6 ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.struct4.le ℓ hℓ _ (eqGt_andAnd_posPath hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, impImp, fn224⟩ := add_sum_mul_sub_le_and_nonnegZero atTop s.v s.β
        (fun k β => finiteEqOfFinite m.F (eqGtPull k (s.defRescaleByImpImp β))) (fun β => finiteEqOfFinite (limUnderAtTopEq m) (s.defRescaleByImpImp β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (finiteEqOfFinite m.F (eqGtPull k s) - m.Δ ℓ (eqGtPull k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (finiteEqOfFinite (limUnderAtTopEq m) s - limUnderAtTopEqGtTheorem (m.Δ ℓ) s)) (fun β => lim.tendsto (s.defRescaleByImpImp β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((h6 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.struct4.star _ (eqGt_andAnd_posPath hs k) P hP)
      exact ⟨sh, w, share, impImp, fn224.trans (le_add_of_nonneg_right hε.le)⟩ }

end CoreLib.NSStruct2
