module

public import Arithmetic.CoreLib.CoordIdxImpCoordIdx
import Arithmetic.CoreLib.Struct.OneOneEqPairedSub

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.NSLe
open VarPath
set_option linter.unusedSectionVars false

variable {N : Type} [Alphabet N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : ImpImp4 N ρ κ) : ImpImp4 N ρ κ := s.eqGtDefDefRescaleImpImp (lift ϱ I)

theorem eq488 (ϱ : ℝ) (s : ImpImp4 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : ImpImp4 N ρ' κ') :
    up ϱ I (s.fn246 u s') = (up ϱ I s).fn246 u (up ϱ I s') := by
  simp only [ImpImp4.fn246, ImpImp4.eqGtDefDefRescaleImpImp, ImpImp4.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem paired_eq_paired_lift (ϱ : ℝ) (x x' : VarPath N) (ϑ : ℝ) :
    up ϱ I (ImpImp4.paired x x' ϑ) = ImpImp4.paired (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  simp only [ImpImp4.paired, ImpImp4.eqGtDefDefRescaleImpImp, apply_ite (lift ϱ I)]

theorem supported2 {s : ImpImp4 N ρ κ} (h : s.Supported I) (le : I ⊆ I') : s.Supported I' := fun i => (h i).tame2 le

theorem supported3 {s : ImpImp4 N ρ κ} {s' : ImpImp4 N ρ' κ'} (h : s.Supported I) (h' : s'.Supported I) (u : Matrix ρ κ' ℤ) :
    (s.fn246 u s').Supported I := by
  rintro (i | i)
  exacts [h i, h' i]

theorem paired_supported {x x' : VarPath N} (h : x.Tame I) (h' : x'.Tame I) (ϑ : ℝ) : (ImpImp4.paired x x' ϑ).Supported I := by
  rintro (_ | _)
  exacts [h, h']

theorem paired_andAnd {Q : VarPath N → Prop} {x x' : VarPath N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (ImpImp4.paired x x' ϑ).AndAnd Q := ImpImp4.oneOne_andAnd h h' 0 ϑ

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : ImpImp4 N ρ κ} {s' : ImpImp4 N ρ' κ'}

theorem aux258 (hs : s.AndAnd IsTame) : ∃ I, s.Supported I := and10 s.x hs.1

theorem supported_and_supported (hs : s.AndAnd IsTame) (hs' : s'.AndAnd IsTame) : ∃ I, s.Supported I ∧ s'.Supported I :=
  let ⟨I, h⟩ := aux258 hs
  let ⟨I', h'⟩ := aux258 hs'
  ⟨I ∪ I', supported2 h Finset.subset_union_left, supported2 h' Finset.subset_union_right⟩

theorem andAnd_posPath (hs : s.AndAnd IsTame) (on : s.Supported I) : ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).AndAnd VarPath.PosPath :=
  (eventually_all.2 fun i => (on i).lift_posPath).mono fun _ h => ⟨h, hs.2⟩

variable {f f' : ImpImpImpStructure N}

theorem union_eqGt_eq_gt (hf : Struct52 VarPath.PosPath f) (hs : s.AndAnd IsTame) (on : s.Supported I) {x' : VarPath N} (field137 : x'.Tame I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.eqGtDefDefRescaleImpImp fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [andAnd_posPath hs on, field137.lift_posPath, eventually_ge_atTop 0] with ϱ valid chain x2
  rw [← hf.context _ I I' _ valid (fun i => (on i).lift x2) chain (field137.lift x2) hd]
  simp only [ImpImp4.eqGtDefDefRescaleImpImp, fun i => add_lift_union_eq (on i) field137 hd x2]

theorem eq189 (hf : Struct52 VarPath.PosPath f) (hs : s.AndAnd IsTame) (on : s.Supported I) (field137 : s.Supported I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  have fn166 : ∀ {A B : Finset N}, s.Supported A → ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (A ∪ B) s) = f (up ϱ A s) := fun {A B} h => by
    simpa only [add_trivObj_eq, Finset.union_sdiff_self_eq_union] using!
      union_eqGt_eq_gt hf hs h (trivObj_varPath_tame (I := B \ A)) Finset.disjoint_sdiff
  filter_upwards [fn166 (B := I') on, fn166 (B := I) field137] with ϱ e e'
  rw [← e, ← e', Finset.union_comm]

structure TendstoFintypeDecidableEq (l : Filter ℝ) (f f' : ImpImpImpStructure N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : ImpImp4 N ρ κ} {I : Finset N},
    s.AndAnd IsTame → s.Supported I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def limUnderEqGt (l : Filter ℝ) (f : ImpImpImpStructure N) : ImpImpImpStructure N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.Supported) s)

variable {l : Filter ℝ}

theorem tendstoFintype_limUnder2 (hl : l ≤ atTop) (hf : Struct52 VarPath.PosPath f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : ImpImp4 N ρ κ} {I : Finset N},
      s.AndAnd IsTame → s.Supported I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) : TendstoFintypeDecidableEq l f (limUnderEqGt l f) where
  tendsto hs on :=
    have x2 := Classical.epsilon_spec (aux258 hs)
    (tendsto_nhds_limUnder (conv hs x2)).congr' (hl (eq189 hf hs x2 on))

namespace TendstoFintypeDecidableEq
variable [l.NeBot] (lim : TendstoFintypeDecidableEq l f f') (hl : l ≤ atTop)
include lim hl

theorem eq (hs : s.AndAnd IsTame) (hs' : s'.AndAnd IsTame) (on : s.Supported I) (field137 : s'.Supported I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (hl h)) (lim.tendsto hs' field137)

theorem le (hs : s.AndAnd IsTame) (hs' : s'.AndAnd IsTame) (on : s.Supported I) (field137 : s'.Supported I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' field137) (hl h)

theorem move (hf : Struct52 VarPath.PosPath f) (s : ImpImp4 N ρ κ) (g : Equiv.Perm (Sample N)) (hs : s.AndAnd IsTame)
    (hg : IsRenaming g) : f' (s.eqGtDefDefRescaleImpImp (VarPath.move g)) = f' s := by
  obtain ⟨A, eq_gt_eq_gt2⟩ := hg
  obtain ⟨B, on⟩ := aux258 hs
  replace eq_gt_eq_gt2 := eq_gt_eq_gt2.mono (Finset.subset_union_left (s₂ := B))
  replace on := supported2 on (Finset.subset_union_right (s₁ := A))
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨_, eq_gt_eq_gt2⟩, hs.2⟩ hs
    (fun i => (on i).move eq_gt_eq_gt2.ofCoords_move_eq_ofCoords_move.1 eq_gt_eq_gt2.ofCoords_move_eq_ofCoords_move.2) on ((andAnd_posPath hs on).mono fun ϱ valid => ?_)
  rw [← hf.move _ g valid ⟨_, eq_gt_eq_gt2⟩]
  simp only [ImpImp4.eqGtDefDefRescaleImpImp, lift_move_eq_move eq_gt_eq_gt2]

theorem field133 (hf : Struct52 VarPath.PosPath f) : Struct52 IsTame f' where
  add s s' hs hs' := by
    obtain ⟨I, on, field137⟩ := supported_and_supported hs hs'
    refine tendsto_nhds_unique ((lim.tendsto (hs.aux16 hs') (supported3 on field137 0)).congr' (hl ?_))
      ((lim.tendsto hs on).add (lim.tendsto hs' field137))
    filter_upwards [andAnd_posPath hs on, andAnd_posPath hs' field137] with ϱ valid valid'
    rw [ImpImp4.aux16, eq488]
    exact hf.add _ _ valid valid'
  diag x β hx := by
    have hs := ImpImp4.andAnd hx β
    obtain ⟨I, on⟩ := aux258 hs
    exact tendsto_nhds_unique ((lim.tendsto hs on).congr'
      (hl ((andAnd_posPath hs on).mono fun ϱ valid => hf.diag _ β valid.1))) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' fn94 hq := by
    obtain ⟨I, on, field137⟩ := supported_and_supported hs hs'
    refine lim.le hl hs' hs field137 on ?_
    filter_upwards [andAnd_posPath hs on, andAnd_posPath hs' field137] with ϱ valid valid'
    exact hf.mono _ _ p p' q valid valid' e e' fn94 fun i i' hi => ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  fn103 s u s' hs hs' hb := by
    obtain ⟨I, on, field137⟩ := supported_and_supported hs hs'
    refine lim.le hl (hs.aux16 hs') hb (supported3 on field137 0) (supported3 on field137 u) ?_
    filter_upwards [andAnd_posPath hs on, andAnd_posPath hs' field137, andAnd_posPath hb (supported3 on field137 u)]
      with ϱ valid valid' block
    rw [eq488] at block
    rw [ImpImp4.aux16, eq488, eq488]
    exact hf.fn103 _ u _ valid valid' block
  move s g hs hg := lim.move hl hf s g hs hg
  context s I I' x' hs on _ field137 hd :=
    lim.eq hl ⟨fun i => ⟨_, (on i).add field137 hd⟩, hs.2⟩ hs (fun i => (on i).add field137 hd) on
      (union_eqGt_eq_gt hf hs on field137 hd)
  raise s c hs := by
    obtain ⟨I, on⟩ := aux258 hs
    exact tendsto_nhds_unique ((lim.tendsto (s := s.defRescaleByImpImp fun i => s.β i + c) hs on).congr'
      (hl ((andAnd_posPath hs on).mono fun ϱ valid => hf.raise _ c valid))) ((lim.tendsto hs on).add_const _)

theorem eqEqEq2 [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : ImpImp4 N ρ κ, s.AndAnd VarPath.PosPath → (s.eqEqEq2 i q c).AndAnd VarPath.PosPath → f (s.eqEqEq2 i q c) = f s)
    (hs : s.AndAnd IsTame) (hs' : (s.eqEqEq2 i q c).AndAnd IsTame) : f' (s.eqEqEq2 i q c) = f' s :=
  let ⟨_, on⟩ := aux258 hs
  lim.eq hl hs' hs on on ((andAnd_posPath hs on).mono fun _ valid => hf _ valid ⟨valid.1, hs'.2⟩)

theorem struct4 {Δ Δ' : ℕ → ImpImpImpStructure N} (h : Struct16 VarPath.PosPath f Δ)
    (h6 : ∀ ℓ : ℕ, ℓ.Prime → TendstoFintypeDecidableEq l (Δ ℓ) (Δ' ℓ)) : Struct16 IsTame f' Δ' where
  field133 ℓ hℓ := (h6 ℓ hℓ).field133 hl (h.field133 ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ _ i := (h6 ℓ hℓ).eqEqEq2 hl fun s => h.prime ℓ hℓ s i
  le ℓ hℓ _ _ _ _ _ _ hs :=
    let ⟨_, on⟩ := aux258 hs
    le_of_tendsto_of_tendsto ((h6 ℓ hℓ).tendsto hs on) (lim.tendsto hs on)
      (hl ((andAnd_posPath hs on).mono fun _ valid => h.le ℓ hℓ _ valid))
  star s hs P hP ε hε := by
    obtain ⟨I, on⟩ := aux258 hs
    obtain ⟨sh, w, share, impImp, fn224⟩ := add_sum_mul_sub_le_and_nonnegZero l s.v s.β
      (fun ϱ β => f (up ϱ I (s.defRescaleByImpImp β))) (fun β => f' (s.defRescaleByImpImp β))
      (fun ϱ => ∑ ℓ ∈ P, Real.log ℓ * (f (up ϱ I s) - Δ ℓ (up ϱ I s)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s := s.defRescaleByImpImp β) hs on)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub ((h6 ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _)
      (hl ((andAnd_posPath hs on).mono fun _ valid => h.star _ valid P hP))
    exact ⟨sh, w, share, impImp, fn224.trans (le_add_of_nonneg_right hε.le)⟩
end TendstoFintypeDecidableEq

end CoreLib.NSLe
