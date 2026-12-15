module

public import Arithmetic.CoreLib.NSEq.TopVarTMoveEq

@[expose] public section

open Filter Topology
noncomputable section
namespace CoreLib.NSEq6
open NeZeroImp VarPath

structure Struct12 {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace Struct12
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : Struct12 fun _ : ℝ => a :=
  ⟨(Set.finite_singleton a).subset (by rintro _ ⟨_, rfl⟩; rfl), fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : Struct12 f) (hg : Struct12 g) (φ : α → β → γ) : Struct12 fun t => φ (f t) (g t) where
  finite := (hf.finite.image2 φ hg.finite).subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, rfl⟩)
  left t := by
    filter_upwards [hf.left t, hg.left t] with s h₁ h₂
    rw [h₁, h₂]

theorem map (hf : Struct12 f) (φ : α → γ) : Struct12 fun t => φ (f t) := hf.map₂ hf fun a _ => φ a

theorem zero3 (c : ℝ) : Struct12 fun t : ℝ => t ≤ c where
  finite := Set.toFinite _
  left t := by
    rcases le_or_gt t c with h | h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      exact propext (iff_of_true (hs.trans h) h)
    · filter_upwards [Ioc_mem_nhdsLE h] with s hs
      exact propext (iff_of_false hs.1.not_ge h.not_ge)

theorem aux220 {f' : ℝ → α} (hf : Struct12 f) (hf' : Struct12 f') (c : ℝ) : Struct12 fun t => if t ≤ c then f t else f' t := by
  classical
  convert (zero3 c).map₂ (hf.map₂ hf' Prod.mk) fun p z => if p then z.1 else z.2

theorem comp (hf : Struct12 f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : Struct12 fun t => f (φ t) where
  finite := hf.finite.subset (Set.range_comp_subset_range φ f)
  left t :=
    have maps : Set.MapsTo φ (Set.Iic t) (Set.Iic (φ t)) := fun _ hs => hm hs
    (hc.continuousWithinAt.tendsto_nhdsWithin maps).eventually (hf.left (φ t))

theorem eq112 (hf : Struct12 f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by simpa using hs)⟩

end Struct12

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' : Finset N} {x x' : VarPath N} {Y Y' : ℝ → VarT N}

theorem struct5 (h : x.Tame I) : Struct12 x where
  finite := h.finite
  left t := by
    obtain ⟨ε, hε, h⟩ := h.left t
    filter_upwards [Ioc_mem_nhdsLE (sub_lt_self t hε)] with s hs using h s hs

structure Struct46 (I : Finset N) (Y : ℝ → VarT N) : Prop where
  fn196 : Struct12 Y
  mono : Monotone Y
  on : ∀ t, (Y t).Supported I
  low : ∃ t, Y t ≤ ofCoords I
  high : ∃ t, Y t = ⊤

def leZeroOffPart (I : Finset N) (Y : ℝ → VarT N) : VarPath N := fun t => if t ≤ 0 then Y t ⊓ offPart I else Y t

theorem supported4 (x : VarPath N) (I : Finset N) (t : ℝ) : (x.fn70 I t).Supported I := le_sup_right

theorem leZero_eq2 (h : ∀ t, (Y t).Supported I) : (leZeroOffPart I Y).fn70 I = Y := by
  funext t
  rw [VarPath.fn70, leZeroOffPart]
  split_ifs
  exacts [offPart_ofCoords_eq (h t), sup_eq_left.2 (h t)]

theorem leZero_eq (h : x.Tame I) : leZeroOffPart I (x.fn70 I) = x := by
  funext t
  rw [leZeroOffPart]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem struct31 (h : x.Tame I) : Struct46 I (x.fn70 I) where
  fn196 := (struct5 h).map (· ⊔ ofCoords I)
  mono _ _ st := sup_le_sup_right (h.mono st) _
  on := supported4 x I
  low := h.low.imp fun t ht => by rw [VarPath.fn70, ht, bot_sup_eq]
  high := h.high.imp fun t ht => by rw [VarPath.fn70, ht, top_sup_eq]

theorem Struct46.tame3 (h : Struct46 I Y) : (leZeroOffPart I Y).Tame I := by
  have fn196 : Struct12 (leZeroOffPart I Y) := (h.fn196.map (· ⊓ offPart I)).aux220 h.fn196 0
  refine ⟨fun s t st => ?_, fn196.finite, fn196.eq112, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [leZeroOffPart, leZeroOffPart]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono st), inf_le_left.trans (h.mono st), absurd (st.trans ht) hs, h.mono st]
  · obtain ⟨t, ht⟩ := h.low
    exact ⟨min t 0, (ite_eq_left (min_le_right _ _)).trans (offPart_eq_bot ((h.mono (min_le_left _ _)).trans ht))⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨max t 1, (ite_eq_right (zero_lt_one.trans_le (le_max_right _ _)).not_ge).trans
      (top_le_iff.1 (ht.ge.trans (h.mono (le_max_left _ _))))⟩
  · rw [leZeroOffPart, ite_eq_right ht.not_ge]
    exact h.on t
  · rw [leZero_eq2 h.on, leZeroOffPart, ite_eq_left ht]

theorem Struct46.comp (h : Struct46 I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    Struct46 I fun t => Y (φ t) :=
  ⟨h.fn196.comp hc hm, h.mono.comp hm, fun _ => h.on _, hs.exists.1 h.low, hs.exists.1 h.high⟩

theorem Struct46.aux41 (h : Struct46 I Y) (h' : Struct46 I' Y') : Struct46 (I ∪ I') fun t => Y t ⊓ Y' t where
  fn196 := h.fn196.map₂ h'.fn196 (· ⊓ ·)
  mono := h.mono.inf h'.mono
  on t := supported_union2 (h.on t) (h'.on t)
  low := by
    obtain ⟨t, ht⟩ := h.low
    obtain ⟨t', ht'⟩ := h'.low
    refine ⟨min t t', fun a b e => ofCoords_iff_mem_eq.2 fun n hn => ?_⟩
    rcases Finset.mem_union.1 hn with hn | hn
    exacts [ofCoords_iff_mem_eq.1 (ht (h.mono (min_le_left _ _) e.1)) n hn,
      ofCoords_iff_mem_eq.1 (ht' (h'.mono (min_le_right _ _) e.2)) n hn]
  high := by
    obtain ⟨t, ht⟩ := h.high
    obtain ⟨t', ht'⟩ := h'.high
    exact ⟨max t t', top_le_iff.1 (le_inf (ht.ge.trans (h.mono (le_max_left _ _)))
      (ht'.ge.trans (h'.mono (le_max_right _ _))))⟩

theorem struct_eq_gt_le {Z : VarT N} (h : Z.Supported I) (a b : ℝ) (hab : a ≤ b) :
    Struct46 I fun t => if t ≤ a then ofCoords I else if t ≤ b then Z else ⊤ where
  fn196 := (Struct12.const _).aux220 ((Struct12.const _).aux220 (Struct12.const _) b) a
  mono s t st := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact h | (exfalso; linarith)
  on t := by
    split_ifs
    exacts [le_rfl, h, le_top]
  low := ⟨a, (ite_eq_left le_rfl).le⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem eq533 (Z : VarT N) (I : Finset N) :
    F Z = leZeroOffPart I fun t => if t ≤ 0 then ofCoords I else if t ≤ 1 then Z else ⊤ := by
  funext t
  rw [F, leZeroOffPart]
  split_ifs
  exacts [ofCoords_offPart_eq_bot.symm, rfl, rfl]

theorem leSub_eq_leZero_eq (Z : VarT N) (I : Finset N) :
    leSubOne Z I = leZeroOffPart I fun t => if t ≤ -1 then ofCoords I else if t ≤ 0 then Z else ⊤ := by
  funext t
  rw [leSubOne, leZeroOffPart]
  split_ifs
  exacts [ofCoords_offPart_eq_bot.symm, by exfalso; linarith, rfl, rfl]

theorem lift_eq_leZero_eq (ϱ : ℝ) (I : Finset N) (x : VarPath N) : x.lift ϱ I = leZeroOffPart I fun t => x.fn70 I (t - ϱ) := rfl

theorem div_le_zero_iff {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by rw [div_le_iff₀ hξ, zero_mul]

theorem leZero_rescaleBy_eq_leZero {ξ : ℝ} (hξ : 0 < ξ) : (leZeroOffPart I Y).rescaleBy ξ = leZeroOffPart I fun t => Y (t / ξ) := by
  funext t
  simp only [rescaleBy, leZeroOffPart, div_le_zero_iff hξ]

theorem leZero_add_leZero_eq (h : ∀ t, (Y t).Supported I) (h' : ∀ t, (Y' t).Supported I') (hd : Disjoint I I') :
    (leZeroOffPart I Y).add (leZeroOffPart I' Y') = leZeroOffPart (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [add, leZeroOffPart]
  split_ifs
  exacts [offPart_eq_offPart_union (h t) (h' t) hd, rfl]

theorem leZero_move_eq_leZero {g : Equiv.Perm (Sample N)} (h : (offPart I).move g = offPart I') :
    (leZeroOffPart I Y).move g = leZeroOffPart I' fun t => (Y t).move g := by
  funext t
  simp only [VarPath.move, leZeroOffPart]
  split_ifs
  exacts [by rw [VarT.move_eq_move2, h], rfl]

theorem Struct46.move (h : Struct46 I Y) {g : Equiv.Perm (Sample N)} (hg : (ofCoords I).move g = ofCoords I') :
    Struct46 I' fun t => (Y t).move g where
  fn196 := h.fn196.map _
  mono := (monotone_move g).comp h.mono
  on t := hg.ge.trans (monotone_move g (h.on t))
  low := h.low.imp fun _ ht => (monotone_move g ht).trans hg.le
  high := h.high.imp fun _ ht => by rw [ht, top_varT_move_eq]

theorem add_eq_leZero_union (h : x.Tame I) (h' : x'.Tame I') (hd : Disjoint I I') :
    x.add x' = leZeroOffPart (I ∪ I') fun t => x.fn70 I t ⊓ x'.fn70 I' t := by
  rw [← leZero_add_leZero_eq (supported4 x I) (supported4 x' I') hd, leZero_eq h, leZero_eq h']

theorem tame_inter (h : x.Tame I) (h' : x.Tame I') : x.Tame (I ∩ I') := by
  refine ⟨h.mono, h.finite, h.left, h.low, h.high, fun t ht => supported_inter2 (h.pos t ht) (h'.pos t ht), fun t ht => ?_⟩
  have h6 : ∀ {J}, x.Tame J → Eq17 J (x t) := fun tendstoAtTop => tendstoAtTop.neg t ht ▸ offPart3 (supported4 x _ t)
  exact ((h6 h).inter2 (h6 h')).eq_ofCoords_offPart
    (le_offPart_inter ((h.neg t ht).le.trans inf_le_right) ((h'.neg t ht).le.trans inf_le_right))

end CoreLib.NSEq6
