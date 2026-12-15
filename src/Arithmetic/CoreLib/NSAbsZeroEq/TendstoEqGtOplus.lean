module

public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.EqGtSupEq

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib
universe u

namespace NSAbsZeroEq2
variable {R : Type} [CommRing R] {M : LatticeSystemStrictFintypeSubRel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le_add18 (A B C : M.toLatticeSystem.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  rw [add_add_add_comm, add_comm (M.rel B A)]
  exact add_le_add (M.rel_le_rel_add_rel A B C) (M.rel_le_rel_add_rel C B A)

theorem eq345 {A B : M.toLatticeSystem.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B :=
  le_antisymm (M.strict (add_eq_zero.1 h).1) (M.strict (add_eq_zero.1 h).2)

scoped instance subInst : EMetricSpace (M.toLatticeSystem.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by rw [M.rel_eq_zero2, add_zero]
  edist_comm A B := add_comm _ _
  edist_triangle := le_add18
  eq_of_edist_eq_zero := eq345

theorem edist_eq_rel_add_rel (A B : M.toLatticeSystem.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem rel_le_edist2 (A B : M.toLatticeSystem.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem rel_le_edist (A B : M.toLatticeSystem.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_tendsto_eq_gt_rel_add {α : Type*} {l : Filter α} {A : α → M.toLatticeSystem.Sub ι} {B : M.toLatticeSystem.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) := by
  simp only [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero, edist_eq_rel_add_rel]
  refine ⟨fun h ε hε => (h ε hε).mono fun _ => le_of_lt, fun h ε hε => ?_⟩
  obtain ⟨δ, h₀, h₁⟩ := exists_between hε
  exact (h δ h₀).mono fun _ hx => hx.trans_lt h₁

theorem continuous_sub_eq_gt_rel_one : Continuous fun p : M.toLatticeSystem.Sub ι × M.toLatticeSystem.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 (by simp) fun p q => ?_
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.rel_le_rel_add_rel _ q.1 _).trans (add_le_add le_rfl (M.rel_le_rel_add_rel _ _ _))
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) :=
        add_le_add ((rel_le_edist2 _ _).trans (le_max_left _ _))
          (add_le_add le_rfl ((rel_le_edist _ _).trans (le_max_right _ _)))
    _ = _ := by ring

theorem continuous6 {f : M.toLatticeSystem.Sub ι → M.toLatticeSystem.Sub κ} (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) :
    Continuous f :=
  LipschitzWith.continuous (K := 1) fun A B => by
    rw [ENNReal.coe_one, one_mul]
    exact add_le_add (h A B) (h B A)

theorem continuous_sub_eq_gt_one {μ : Type} [Fintype μ] {f : M.toLatticeSystem.Sub ι → M.toLatticeSystem.Sub κ → M.toLatticeSystem.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toLatticeSystem.Sub ι × M.toLatticeSystem.Sub κ => f p.1 p.2 :=
  LipschitzWith.continuous (K := 2) fun p q => by
    refine (add_le_add (h _ _ _ _) (h _ _ _ _)).trans ?_
    rw [add_add_add_comm, ENNReal.coe_two, two_mul]
    exact add_le_add (le_max_left (edist p.1 q.1) (edist p.2 q.2)) (le_max_right (edist p.1 q.1) (edist p.2 q.2))

theorem continuous_map_eq_tov747052 (t : Matrix κ ι R) : Continuous (LatticeSystem.Sub.map (M := M.toLatticeSystem) t) :=
  continuous6 (M.rel_le_rel6 t)
theorem continuous_pullback_eq_tov747052 (t : Matrix κ ι R) : Continuous (LatticeSystem.Sub.pullback (M := M.toLatticeSystem) t) :=
  continuous6 (M.rel_pullback_le_rel t)
theorem continuous_sub_eq_gt3 : Continuous fun p : M.toLatticeSystem.Sub ι × M.toLatticeSystem.Sub ι => p.1 ⊓ p.2 :=
  continuous_sub_eq_gt_one M.rel_le_rel_add_rel3
theorem continuous_sub_eq_gt2 : Continuous fun p : M.toLatticeSystem.Sub ι × M.toLatticeSystem.Sub ι => p.1 ⊔ p.2 :=
  continuous_sub_eq_gt_one M.rel_le_rel_add_rel2
theorem continuous_sub_eq_gt : Continuous fun p : M.toLatticeSystem.Sub ι × M.toLatticeSystem.Sub κ => p.1.oplus p.2 :=
  continuous_sub_eq_gt_one fun A A' B B' => (M.rel_oplus_eq_rel A A' B B').le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toLatticeSystem.Sub ι} {S S' : M.toLatticeSystem.Sub ι} {B : α → M.toLatticeSystem.Sub κ}
  {T : M.toLatticeSystem.Sub κ}
theorem tendsto_eq_gt_rel_rel (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_sub_eq_gt_rel_one.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_eq_gt_map (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) : Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_map_eq_tov747052 t).tendsto S).comp h
theorem tendsto_eq_gt_pullback (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).pullback t) l (𝓝 (T.pullback t)) := ((continuous_pullback_eq_tov747052 t).tendsto T).comp h
theorem tendsto_eq_gt5 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) := by
  simpa only [Function.comp_def] using (continuous_sub_eq_gt3.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_eq_gt_oplus (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).oplus (B x)) l (𝓝 (S.oplus T)) := by
  simpa only [Function.comp_def] using (continuous_sub_eq_gt.tendsto (S, T)).comp (h.prodMk_nhds h')
end Tendsto

theorem isClosed_abs_one_le : IsClosed {p : M.toLatticeSystem.Sub ι × M.toLatticeSystem.Sub ι | p.1 ≤ p.2} := by
  have h : {p : M.toLatticeSystem.Sub ι × M.toLatticeSystem.Sub ι | p.1 ≤ p.2} = {p | M.rel p.1 p.2 = 0} :=
    Set.ext fun _ => ⟨M.rel2, M.strict⟩
  rw [h]
  exact isClosed_eq continuous_sub_eq_gt_rel_one continuous_const

private def absZeroEq8 (u : ℕ → M.toLatticeSystem.Sub ι) (n : ℕ) : ℕ → M.toLatticeSystem.Sub ι
  | 0 => u n
  | k + 1 => absZeroEq8 u n k ⊔ u (k + 1 + n)

private theorem add_le_absZero (u : ℕ → M.toLatticeSystem.Sub ι) (n k : ℕ) : u (k + n) ≤ absZeroEq8 u n k := by
  cases k with
  | zero => rw [zero_add]; exact le_rfl
  | succ k => exact le_sup_right

private theorem monotone_absZero3 (u : ℕ → M.toLatticeSystem.Sub ι) (n : ℕ) : Monotone (absZeroEq8 u n) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem absZero_add_one_le_absZero_add_one (u : ℕ → M.toLatticeSystem.Sub ι) (n k : ℕ) : absZeroEq8 u (n + 1) k ≤ absZeroEq8 u n (k + 1) := by
  induction k with
  | zero => exact (le_of_eq (by rw [absZeroEq8, add_comm])).trans (add_le_absZero u n (0 + 1))
  | succ k ih =>
    refine sup_le_sup ih (le_of_eq ?_)
    congr 1
    omega

private theorem rel_absZero_le_sum (u : ℕ → M.toLatticeSystem.Sub ι) (n k : ℕ) :
    M.rel (absZeroEq8 u n k) (u n) ≤ ∑ j ∈ Finset.range k, M.rel (u (j + n + 1)) (u (j + n)) := by
  induction k with
  | zero => exact (M.rel_eq_zero2 _).le
  | succ k ih =>
    rw [Finset.sum_range_succ_comm]
    refine (M.rel_le_rel_add_rel _ (absZeroEq8 u n k) _).trans (add_le_add ?_ ih)
    rw [absZeroEq8, M.rel_eq_rel11, Nat.add_right_comm]
    exact M.rel_le_rel3 _ (add_le_absZero u n k)

private theorem sub_and_and_rel (u : ℕ → M.toLatticeSystem.Sub ι) (h : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞) :
    ∃ D : ℕ → M.toLatticeSystem.Sub ι, Antitone D ∧ ∀ n, u n ≤ D n ∧
      M.rel (D n) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := by
  have hb : ∀ n k, M.rel (absZeroEq8 u n k) (u n) ≤ ∑' j, M.rel (u (j + n + 1)) (u (j + n)) := fun n k =>
    (rel_absZero_le_sum u n k).trans (ENNReal.sum_le_tsum _)
  have hfin : ∀ n, ∑' j, M.rel (u (j + n + 1)) (u (j + n)) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
      fun j => M.rel (u (j + 1)) (u j))
  choose D hD hlim using fun n => M.complete.up (absZeroEq8 u n) (monotone_absZero3 u n)
    (ne_top_of_le_ne_top (hfin n) (iSup_le (hb n)))
  have hle : ∀ n X c, (∀ k, M.rel (absZeroEq8 u n k) X ≤ c) → M.rel (D n) X ≤ c := fun n X c hc => by
    refine ge_of_tendsto' (x := atTop) (f := fun k => M.rel (D n) (absZeroEq8 u n k) + c) ?_ fun k =>
      (M.rel_le_rel_add_rel _ _ _).trans (add_le_add le_rfl (hc k))
    simpa using (hlim n).add (tendsto_const_nhds (x := c))
  refine ⟨D, antitone_nat_of_succ_le fun n => M.strict (le_zero_iff.1 (hle _ _ _ fun k => ?_)),
    fun n => ⟨M.strict (hD n 0), hle _ _ _ (hb n)⟩⟩
  exact (M.rel_le_rel7 (absZero_add_one_le_absZero_add_one u n k) _).trans (hD n (k + 1)).le

theorem tendsto_atTop6 (u : ℕ → M.toLatticeSystem.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  have h' : ∑' j, M.rel (u (j + 1)) (u j) ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => rel_le_edist _ _)
  obtain ⟨D, hanti, hD⟩ := sub_and_and_rel u h'
  have h6 : Tendsto (fun n => M.rel (D n) (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ h')
      (fun _ => zero_le) fun n => (hD n).2
  have h8 : ∀ n, M.rel (D 0) (D n) ≤ ∑' j, M.rel (u (j + 1)) (u j) + ∑' j, edist (u j) (u (j + 1)) := fun n => by
    refine (M.rel_le_rel_add_rel _ (u 0) _).trans (add_le_add (hD 0).2 ?_)
    exact (M.rel_le_rel3 _ (hD n).1).trans ((rel_le_edist2 _ _).trans
      ((edist_le_range_sum_edist u n).trans (ENNReal.sum_le_tsum _)))
  obtain ⟨E, hE, hlim⟩ := M.complete.down D hanti
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h', h⟩) (iSup_le h8))
  refine ⟨E, tendsto_iff_tendsto_eq_gt_rel_add.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim.add h6) (fun _ => zero_le) fun n => ?_)⟩
  exact add_le_add (M.rel_le_rel7 (hD n).1 _) (M.rel_le_rel7 (M.strict (hE n)) _)

scoped instance completeSpace : CompleteSpace (M.toLatticeSystem.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => tendsto_atTop6 u ?_
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le)
  simp [ENNReal.tsum_geometric]
end NSAbsZeroEq2

end CoreLib
