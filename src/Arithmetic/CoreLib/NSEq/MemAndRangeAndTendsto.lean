module

public import Arithmetic.CoreLib.NSEq.WindowLeWindow

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.NSEq27
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem le109 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (hX : ∀ n, X ≤ A n)
    (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| le_zero_iff.1 <| ge_of_tendsto' h fun n =>
    (T.toLatticeSystemRelFintypeSubImp.rel_le_rel7 (hX n) Y).trans (T.toLatticeSystemRelFintypeSubImp.rel_le_rel3 _ (hY n))

theorem tendsto_eq_gt_rel_atTop_zero (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.toLatticeSystemRelFintypeSubImp.rel_le_rel4 _ _ _

theorem le_and_tendsto_eq (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, add_zero] using hB), fun n => T.strict (h₀ n), hB⟩

theorem le_and_tendsto_eq_gt_rel_atTop (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, zero_add] using hB), fun n => T.strict (h₀ n), hB⟩

theorem rel_window_ne (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.window φ S) (T.powerOf φ (T.o.pow ι)) ≠ ∞ :=
  SubUnitFintype.rel_ne6 (N := T.toSubUnitFintype) ⟨_, window_mem φ hS⟩ ⟨_, powerOf_pow_mem2 φ⟩

theorem window_add_one_powerOf (n : ℕ) (S : T.Sub ι) : T.window (n + 1 : ℕ) S ⊔ T.powerOf n (T.o.pow ι) = T.window n S :=
  window_eq_window2 (Nat.cast_le.2 n.le_succ) S

theorem window_le_window_and (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.window n S ≤ T.window n (A k)) ∧ Tendsto (fun k => T.rel (T.window n (A k)) (T.window n S)) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => le_and_tendsto_eq (A := fun k => T.window n (A k))
    (fun k => window_mem n (hA k)) (fun k k' h => window_le_window2 n (anti h)) (rel_window_ne n (hA 0))
    fun k => T.toLatticeSystemRelFintypeSubImp.rel_le_rel3 _ (powerOf_pow_le_window n _)
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (le109 (tendsto_eq_gt_rel_atTop_zero (lim (n + 1)) _) (fun k => (le n k).trans (window_add_one_powerOf n _).ge) fun _ => le_rfl)
    (le109 (lim n) (fun k => (sup_le_sup_right (le (n + 1) k) _).trans (window_add_one_powerOf n _).le)
      fun _ => le_rfl)
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.window n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem window_le_window_and_tendsto_eq_gt (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι) (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.window n (A k) ≤ T.window n S) ∧ Tendsto (fun k => T.rel (T.window n S) (T.window n (A k))) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => le_and_tendsto_eq_gt_rel_atTop (A := fun k => T.window n (A k))
    (fun k => window_mem n (hA k)) (fun k k' h => window_le_window2 n (mono h)) (rel_window_ne n hU)
    fun k => (T.toLatticeSystemRelFintypeSubImp.rel_le_rel7 (window_le_window2 n (hAU k)) _).trans
      (T.toLatticeSystemRelFintypeSubImp.rel_le_rel3 _ (powerOf_pow_le_window n _))
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (le109 (lim n) (fun _ => le_rfl)
      fun k => (window_add_one_powerOf n _).ge.trans (sup_le_sup_right (le (n + 1) k) _))
    (le109 (tendsto_eq_gt_rel_atTop_zero (lim (n + 1)) _) (fun _ => le_rfl) fun k => (window_add_one_powerOf n _).le.trans (le n k))
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.window n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem existsMem_eq2 {s : Set (T.Sub ι)} (h : T.MemAndMemLeAnd s S) : T.existsMemAndBot s = S := by
  have ex : ∃ S, T.MemAndMemLeAnd s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [existsMemAndBot, dite_eq_left ex]
  exact le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem existsMem_eq {s : Set (T.Sub ι)} (h : T.MemAndMem2 s S) : T.existsMemAndBotDefSub s = S := by
  have ex : ∃ S, T.MemAndMem2 s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [existsMemAndBotDefSub, dite_eq_left ex]
  exact le_antisymm (h'.2.2 _ h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)

theorem memAnd_range_and_tendsto_eq_gt_rel {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.MemAndMemLeAnd (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel (A t) (T.window φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := window_le_window_and (A := fun k => A k) (fun k => hA k)
    fun k k' hk => anti (Nat.cast_le.2 hk)
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => le272 hS (hA t) fun n => ?_,
    fun B hB le => le272 hB hS fun n => ?_⟩, fun φ => ?_⟩
  · exact (le_window n S).trans (((h n).1 ⌈t⌉₊).trans (window_le_window2 n (anti (Nat.le_ceil t))))
  · exact le109 (h n).2 (fun k => (le _ ⟨k, rfl⟩).trans (le_window n _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (T.toLatticeSystemRelFintypeSubImp.rel_le_rel7 ((anti (Nat.floor_le ht)).trans (le_window _ _)) _).trans
      (T.toLatticeSystemRelFintypeSubImp.rel_le_rel3 _ (window_le_window (Nat.le_ceil φ) S))

theorem memAnd_range_and_tendsto {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.MemAndMem2 (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel S (T.window φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := window_le_window_and_tendsto_eq_gt (A := fun k => A k) (fun k => hA k)
    (fun k k' hk => mono (Nat.cast_le.2 hk)) hU fun k => hAU k
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => le272 (hA t) hS fun n => ?_,
    fun B hB le => le272 hS hB fun n => ?_⟩, fun φ => ?_⟩
  · exact ((mono (Nat.le_ceil t)).trans (le_window n _)).trans ((h n).1 ⌈t⌉₊)
  · exact le109 (h n).2 (fun _ => le_window n S) fun k => window_le_window2 n (le _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.toLatticeSystemRelFintypeSubImp.rel_le_rel7 (le_window _ S) _).trans (T.toLatticeSystemRelFintypeSubImp.rel_le_rel3 _
      ((window_le_window (Nat.le_ceil φ) _).trans (window_le_window2 φ (mono (Nat.floor_le zero_le)))))

theorem rel_ne9 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (window_mem 0 hS)).1 (T.toLatticeSystemRelFintypeSubImp.rel_le_rel7 (le_window 0 S) _)

theorem mem37 (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, le, lim⟩ := le_and_tendsto_eq (A := fun n => T.window n S) (fun n => window_mem n hS)
    (fun n n' hn => window_le_window (Nat.cast_le.2 hn) S) (ENNReal.add_ne_top.2 ⟨(T.fin _ (window_mem (0 : ℕ) hS)).1, h⟩)
    fun n => (T.rel_le_rel_add_rel _ (T.o.pow ι) _).trans
      (add_le_add_right (T.toLatticeSystemRelFintypeSubImp.rel_le_rel3 _ (le_window n S)) _)
  rwa [le_antisymm (le109 lim (fun n => le_window n S) fun _ => le_rfl) (le272 (T.fintypeLe ι hB) hS le)]

end CoreLib.NSEq27
