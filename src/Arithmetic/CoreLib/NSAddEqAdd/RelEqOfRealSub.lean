module

public import Arithmetic.CoreLib.NSAddEqAdd.RelPowerOfPowEqRelWindowAdd
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.EqGtSupEq

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib.NSAddEqAdd2
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_eq_ofReal_sub2 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toSubUnitFintype.fn269 S - T.toSubUnitFintype.fn269 S') := by
  have fin : T.rel S S' ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.rel_le_rel_add_rel _ _ _)
  rw [← eq_sub4 hS hS', fn248, T.rel2 le, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal fin]

theorem le215 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toSubUnitFintype.fn269 S' ≤ T.toSubUnitFintype.fn269 S :=
  (T.toSubUnitFintype.strictMono_eq_gt_one ι).monotone (show (⟨S', hS'⟩ : T.L ι) ≤ ⟨S, hS⟩ from le)

theorem isLUB_range_and_eq {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toSubUnitFintype.fn269 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toSubUnitFintype.fn269 b = v := by
  obtain ⟨b, le, lim'⟩ := T.toSubUnitFintype.le_and_tendsto_eq3 ι (fun n => ⟨a n, ha n⟩) mono lim.bddAbove_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.le93 (l := atTop) (.aux244
    (by simpa using ENNReal.tendsto_ofReal (lim'.const_sub (T.toSubUnitFintype.fn269 b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.rel_le_rel3 _ (hU ⟨n, rfl⟩)).trans_eq (rel_eq_ofReal_sub2 b.2 (ha n) (le n))

theorem isGLB_range_and_eq {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toSubUnitFintype.fn269 (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toSubUnitFintype.fn269 b = v := by
  obtain ⟨b, le, lim'⟩ := T.toSubUnitFintype.le_and_tendsto_eq_gt_one_atTop ι (fun n => ⟨a n, ha n⟩) anti lim.bddBelow_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.le93 (l := atTop) (.aux244
    (by simpa using ENNReal.tendsto_ofReal (lim'.sub_const (T.toSubUnitFintype.fn269 b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.rel_le_rel7 (hU ⟨n, rfl⟩) _).trans_eq (rel_eq_ofReal_sub2 (ha n) b.2 (le n))

theorem isLUB3 {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.powerOf φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let s : Set (T.L ι) := {J | J.1 ∈ lowerBounds (upperBounds G)}
  have window : ∀ g (hg : g ∈ G), (⟨_, T.fintypeMemPowerOfPowMem φ g (hG g hg)⟩ : T.L ι) ∈ s :=
    fun g hg U hU => sup_le (hU hg) (hU hφ)
  obtain ⟨N, hN, fn94⟩ := ModularVal.isLUB3 (s := s)
    (fun J tendstoAtTop J' hJ' => ⟨J ⊔ J', fun U hU => sup_le (tendstoAtTop hU) (hJ' hU), le_sup_left, le_sup_right⟩)
    ⟨_, window _ hφ⟩ ⟨_, Set.forall_mem_image.2 fun J tendstoAtTop => le215 hS J.2 (tendstoAtTop le)⟩
  refine ⟨N, N.2, fun g hg => le_sup_left.trans (show _ ≤ N.1 from hN.1 (window g hg)),
    fun U hU => T.le127 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h6⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 h6.1
  obtain ⟨_, ⟨J, tendstoAtTop, rfl⟩, lt, -⟩ := fn94.exists_between (sub_lt_self _ hδ₀)
  refine (T.rel_le_rel3 _ (tendstoAtTop hU)).trans ((rel_eq_ofReal_sub2 N.2 J.2 (hN.1 tendstoAtTop)).trans_le ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_comm.1 lt.le)).trans h6.2.le

end CoreLib.NSAddEqAdd2
