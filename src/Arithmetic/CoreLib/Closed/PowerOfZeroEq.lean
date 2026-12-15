module

public import Arithmetic.CoreLib.Closed.FintypeDecidableEqMem
import Arithmetic.CoreLib.NSEq.MemAndRangeAndTendsto

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem mem54 : T.o.pow ι ∈ T.C ι := T.fintypeLe ι (T.mem_unit ι)
theorem le272 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.window φ S') : S ≤ S' :=
  NSEq27.le272 hS hS' h
theorem powerOf_zero_eq2 (hS : S ∈ T.C ι) : T.powerOf 0 S = S :=
  NSEq27.eq305 (T.fintypeMemPowerOf 0 S hS) hS fun φ => by
    rw [NSEq27.window_powerOf_eq_powerOf_window_sub 0 φ hS, NSEq27.powerOf_zero_eq (NSEq27.window_mem _ hS), sub_zero]
theorem powerOf_add_powerOf (s t : ℝ) (hS : S ∈ T.C ι) : T.powerOf (s + t) S = T.powerOf s (T.powerOf t S) :=
  NSEq27.eq305 (T.fintypeMemPowerOf _ S hS) (T.fintypeMemPowerOf s _ (T.fintypeMemPowerOf t S hS)) fun φ => by
    rw [NSEq27.window_powerOf_eq_powerOf_window_sub _ φ hS, NSEq27.window_powerOf_eq_powerOf_window_sub s φ (T.fintypeMemPowerOf t S hS), NSEq27.window_powerOf_eq_powerOf_window_sub t _ hS,
      NSEq27.powerOf_add_eq_powerOf s t (NSEq27.window_mem _ hS), sub_sub]
private theorem powerOf_sub_powerOf_eq (t : ℝ) (hS : S ∈ T.C ι) : T.powerOf (-t) (T.powerOf t S) = S := by
  rw [← powerOf_add_powerOf _ _ hS, neg_add_cancel, powerOf_zero_eq2 hS]
private theorem powerOf_sub_eq2 (t : ℝ) (hS : S ∈ T.C ι) : T.powerOf t (T.powerOf (-t) S) = S := by
  rw [← powerOf_add_powerOf _ _ hS, add_neg_cancel, powerOf_zero_eq2 hS]
private theorem powerOf_le_powerOf3 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.powerOf t S ≤ T.powerOf t S' :=
  le272 (T.fintypeMemPowerOf t S hS) (T.fintypeMemPowerOf t S' hS') fun n => (NSEq27.le_window n _).trans <| by
    rw [NSEq27.window_powerOf_eq_powerOf_window_sub t _ hS, NSEq27.window_powerOf_eq_powerOf_window_sub t _ hS']
    exact NSEq27.powerOf_le_powerOf t (NSEq27.window_mem _ hS) (NSEq27.window_mem _ hS') (NSEq27.window_le_window2 _ h)
theorem powerOf_le_powerOf_iff (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.powerOf t S ≤ T.powerOf t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, powerOf_le_powerOf3 t hS hS'⟩
  simpa only [powerOf_sub_powerOf_eq t hS, powerOf_sub_powerOf_eq t hS'] using powerOf_le_powerOf3 (-t) (T.fintypeMemPowerOf t S hS) (T.fintypeMemPowerOf t S' hS') h
private theorem powerOf_le_iff_le (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.powerOf t S ≤ S' ↔ S ≤ T.powerOf (-t) S' := by
  rw [← powerOf_le_powerOf_iff t hS (T.fintypeMemPowerOf _ S' hS'), powerOf_sub_eq2 t hS']
private theorem le_powerOf_iff_powerOf (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.powerOf t S' ↔ T.powerOf (-t) S ≤ S' := by
  rw [← powerOf_le_powerOf_iff t (T.fintypeMemPowerOf _ S hS) hS', powerOf_sub_eq2 t hS]
theorem powerOf_le_powerOf2 {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.powerOf t S ≤ T.powerOf s S := by
  rw [← sub_add_cancel t s, powerOf_add_powerOf _ _ hS]
  exact T.zeroLeImpFintypeMem _ (sub_nonneg.2 h) _ (T.fintypeMemPowerOf s S hS)
theorem powerOf_bot_sub_eq_bot (t : ℝ) : T.powerOf t (⊥ : T.Sub ι) = ⊥ :=
  NSEq27.eq305 (T.fintypeMemPowerOf t _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [NSEq27.window_powerOf_eq_powerOf_window_sub t φ (T.bot_mem' ι), window, window, bot_sup_eq, bot_sup_eq, NSEq27.powerOf_pow_eq_powerOf_pow]
theorem powerOf_eq_powerOf (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.powerOf t (S ⊔ S') = T.powerOf t S ⊔ T.powerOf t S' := by
  have hs := (T.C ι).sup_mem hS hS'
  have ht := (T.C ι).sup_mem (T.fintypeMemPowerOf t S hS) (T.fintypeMemPowerOf t S' hS')
  exact le_antisymm
    ((powerOf_le_iff_le t hs ht).2 (sup_le ((powerOf_le_iff_le t hS ht).1 le_sup_left) ((powerOf_le_iff_le t hS' ht).1 le_sup_right)))
    (sup_le (powerOf_le_powerOf3 t hS hs le_sup_left) (powerOf_le_powerOf3 t hS' hs le_sup_right))
theorem powerOf_eq_powerOf2 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.powerOf t (S ⊓ S') = T.powerOf t S ⊓ T.powerOf t S' := by
  have hs := (T.C ι).inf_mem hS hS'
  have ht := (T.C ι).inf_mem (T.fintypeMemPowerOf t S hS) (T.fintypeMemPowerOf t S' hS')
  exact le_antisymm (le_inf (powerOf_le_powerOf3 t hs hS inf_le_left) (powerOf_le_powerOf3 t hs hS' inf_le_right))
    ((le_powerOf_iff_powerOf t ht hs).2 (le_inf ((le_powerOf_iff_powerOf t ht hS).1 inf_le_left) ((le_powerOf_iff_powerOf t ht hS').1 inf_le_right)))
theorem powerOf_map_eq_powerOf_map (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.powerOf t (S.map g) = (T.powerOf t S).map g := by
  have hg := T.fintypeMatrixMemMapMem g S hS
  refine NSEq27.eq305 (T.fintypeMemPowerOf t _ hg) (T.fintypeMatrixMemMapMem g _ (T.fintypeMemPowerOf t S hS)) fun φ => ?_
  rw [NSEq27.window_powerOf_eq_powerOf_window_sub t φ hg, NSEq27.window_map_eq_window_map_powerOf_pow, NSEq27.powerOf_map_eq_powerOf t g (NSEq27.window_mem _ hS) (NSEq27.powerOf_pow_mem2 _), NSEq27.powerOf_pow_eq_powerOf_pow,
    NSEq27.window_map_eq_window_map_powerOf_pow, NSEq27.window_powerOf_eq_powerOf_window_sub t φ hS]
theorem powerOf_pullback_eq_powerOf (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.powerOf t (S ⊓ B.pullback g) = T.powerOf t S ⊓ (T.powerOf t B).pullback g := by
  have hs := T.field52 g S hS B hB
  have ht := T.field52 g _ (T.fintypeMemPowerOf t S hS) _ (T.fintypeMemPowerOf t B hB)
  refine le_antisymm (le_inf (powerOf_le_powerOf3 t hs hS inf_le_left) (LatticeSystem.Sub.map_le_iff_le_pullback.1 ?_))
    ((le_powerOf_iff_powerOf t ht hs).2 (le_inf ((le_powerOf_iff_powerOf t ht hS).1 inf_le_left) (LatticeSystem.Sub.map_le_iff_le_pullback.1 ?_)))
  · rw [← powerOf_map_eq_powerOf_map t g hs]
    exact powerOf_le_powerOf3 t (T.fintypeMatrixMemMapMem g _ hs) hB (LatticeSystem.Sub.map_le_iff_le_pullback.2 inf_le_right)
  · rw [← powerOf_map_eq_powerOf_map _ g ht]
    exact (le_powerOf_iff_powerOf t (T.fintypeMatrixMemMapMem g _ ht) hB).1 (LatticeSystem.Sub.map_le_iff_le_pullback.2 inf_le_right)
theorem powerOf_oplus_eq_powerOf (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.powerOf t (S.oplus B) = (T.powerOf t S).oplus (T.powerOf t B) := by
  classical
  have e : ∀ (X : T.Sub ι) (Y : T.Sub κ), X.oplus Y = X.map (Matrix.fromRows 1 0) ⊔ Y.map (Matrix.fromRows 0 1) :=
    fun X Y => by
      rw [← LatticeSystem.Sub.oplus_map_fromCols_eq, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, LatticeSystem.Sub.map_one_matrix_eq]
  rw [e, e, powerOf_eq_powerOf t (T.fintypeMatrixMemMapMem _ S hS) (T.fintypeMatrixMemMapMem _ B hB), powerOf_map_eq_powerOf_map t _ hS, powerOf_map_eq_powerOf_map t _ hB]
private theorem sup_mem2 {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem powerOf_sup_eq_sup (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.powerOf t (s.sup A) = s.sup fun j => T.powerOf t (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact powerOf_bot_sub_eq_bot t
  | cons j s _ ih => rw [Finset.sup_cons, Finset.sup_cons, powerOf_eq_powerOf t (h j) (sup_mem2 s h), ih]
private theorem pow_eq_sup_eq_gt_map_eqOne (n : T.Sub Unit) :
    n.pow ι = Finset.univ.sup fun j : ι => n.map (eqOneZeroTheoremCommRing ℤ fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => LatticeSystem.Sub.mem_pullback_eqOne_one.2 (LatticeSystem.Sub.mem_one_iff_eq_gt_mem.1 hx j))
    (LatticeSystem.Sub.inf_eq_gt_pullback _ _ (sum_eqOne_unit_eq ℤ ι) fun j =>
      Finset.le_sup (f := fun j : ι => n.map (eqOneZeroTheoremCommRing ℤ fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [LatticeSystem.Sub.pow_unit_eq2] using LatticeSystem.Sub.pow_map_le_pow (eqOneZeroTheoremCommRing ℤ fun _ : Unit => j).transpose n
theorem pow_mem_pow2 {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  rw [pow_eq_sup_eq_gt_map_eqOne]
  exact sup_mem2 _ fun _ => T.fintypeMatrixMemMapMem _ n h
theorem pow_mem5 {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := SubUnitFintype.pow_mem_pow2 h
theorem powerOf_pow_eq_powerOf (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.powerOf t (n.pow ι) = (T.powerOf t n).pow ι := by
  rw [pow_eq_sup_eq_gt_map_eqOne, pow_eq_sup_eq_gt_map_eqOne, powerOf_sup_eq_sup t _ fun _ => T.fintypeMatrixMemMapMem _ n h]
  simp only [powerOf_map_eq_powerOf_map t _ h]
theorem pow_unit_eq2 (n : T.Sub Unit) : n.pow Unit = n := LatticeSystem.Sub.pow_unit_eq2 n
theorem mem60 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    LatticeSystem.Sub.fn46 v V ∈ T.C ι := sup_mem2 _ fun i => T.fintypeMatrixMemMapMem _ _ (h i)
theorem powerOf_eq_gt_powerOf (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.powerOf t (LatticeSystem.Sub.fn46 v V) = LatticeSystem.Sub.fn46 v fun i => T.powerOf t (V i) :=
  (powerOf_sup_eq_sup t _ fun i => T.fintypeMatrixMemMapMem _ _ (h i)).trans (Finset.sup_congr rfl fun i _ => powerOf_map_eq_powerOf_map t _ (h i))
theorem powerOf_mem (t : ℝ) (hS : S ∈ T.L ι) : T.powerOf t S ∈ T.L ι := NSEq27.powerOf_mem t hS
private theorem tendsto_eq_gt_rel_window_atTop_rel (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.window φ S) (T.window φ S')) atTop (𝓝 (T.rel S S')) := by
  have mono := NSEq27.monotone_eq_gt_rel S S'
  rw [NSEq27.rel_eq_iSup_rel_window hS hS', ← iSup_eq_iSup_subseq_of_monotone mono tendsto_natCast_atTop_atTop]
  exact tendsto_atTop_iSup mono
theorem rel_powerOf_eq (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.powerOf t S) (T.powerOf t S') = T.rel S S' := by
  refine tendsto_nhds_unique (tendsto_eq_gt_rel_window_atTop_rel (T.fintypeMemPowerOf t S hS) (T.fintypeMemPowerOf t S' hS'))
    (((tendsto_eq_gt_rel_window_atTop_rel hS hS').comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun φ => ?_)
  rw [NSEq27.window_powerOf_eq_powerOf_window_sub t φ hS, NSEq27.window_powerOf_eq_powerOf_window_sub t φ hS', NSEq27.rel_powerOf_eq_rel2 t (NSEq27.window_mem _ hS) (NSEq27.window_mem _ hS'), sub_eq_add_neg]
  rfl
theorem powerOf_eq_sub_mul (t : ℝ) (hS : S ∈ T.L ι) :
    T.toSubUnitFintype.fn269 (T.powerOf t S) = T.toSubUnitFintype.fn269 S - t * Fintype.card ι := by
  rw [NSEq27.powerOf_eq_shift_sub t hS, SubUnitFintype.shift_eq_add_mul, neg_mul, sub_eq_add_neg]
theorem mem_iff_rel_pow (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, NSEq27.mem37 hS⟩
theorem rel_ne9 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := NSEq27.rel_ne9 hS
theorem tendsto_eq_gt_window_atTop (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toSubUnitFintype.fn269 (T.window φ S)) atTop (𝓝 (T.toSubUnitFintype.fn269 S)) := by
  have tail : Tendsto (fun φ : ℝ => T.rel (T.powerOf φ (T.o.pow ι)) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun _ => le_add_self
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tail).const_add (T.toSubUnitFintype.fn269 S)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun φ => ?_
  have h := SubUnitFintype.one_sub_one_eq (N := T.toSubUnitFintype) ⟨_, NSEq27.window_mem φ (T.fintypeLe ι hS)⟩ ⟨S, hS⟩
  rw [T.rel2 (NSEq27.le_window φ S), ENNReal.toReal_zero, sub_zero] at h
  rw [Function.comp_apply, ← T.toLatticeSystemRelFintypeSubImp.rel_eq_rel11 _ S]
  exact (sub_eq_iff_eq_add'.1 h).symm
theorem tendsto_eq_gt_rel3 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.window φ S) (T.window φ S')) atTop (𝓝 (T.rel S S')) := tendsto_eq_gt_rel_window_atTop_rel hS hS'
theorem eq_sub4 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.fn248 S S' = T.toSubUnitFintype.fn269 S - T.toSubUnitFintype.fn269 S' :=
  (SubUnitFintype.one_sub_one_eq (N := T.toSubUnitFintype) ⟨S, hS⟩ ⟨S', hS'⟩).symm
private theorem eq_rel_toReal_sub {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞) (h6 : T.rel S' D ≠ ∞) :
    T.fn248 S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') inf_le_left
  have e' := T.rel_add (le_inf h' h) inf_le_left
  rw [T.fintypeSubRelEqRel] at e e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at h6
  rw [fn248, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add h6.1 h6.2, inf_comm S' S]
  ring
theorem eq_add7 (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.fn248 S U = T.fn248 S S' + T.fn248 S' U := by
  have h6 : T.rel S' (S ⊓ S' ⊓ U) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, h₃⟩) ((T.rel_le_rel_add_rel _ (S ⊓ S') _).trans (add_le_add ?_ ?_))
    · rw [inf_comm, T.fintypeSubRelEqRel]
    · rw [T.fintypeSubRelEqRel]
      exact T.toLatticeSystemRelFintypeSubImp.rel_le_rel7 inf_le_right U
  have fin : ∀ X, T.rel X S' ≠ ∞ → T.rel X (S ⊓ S' ⊓ U) ≠ ∞ := fun X hX =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, h6⟩) (T.rel_le_rel_add_rel _ S' _)
  have l₁ : S ⊓ S' ⊓ U ≤ S := inf_le_left.trans inf_le_left
  have l₂ : S ⊓ S' ⊓ U ≤ S' := inf_le_left.trans inf_le_right
  rw [eq_rel_toReal_sub l₁ inf_le_right (fin S h₁) (fin U h₄), eq_rel_toReal_sub l₁ l₂ (fin S h₁) h6,
    eq_rel_toReal_sub l₂ inf_le_right h6 (fin U h₄)]
  ring
theorem memAnd_range_existsMem_range {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.MemAndMemLeAnd (Set.range A) (T.existsMemAndBot (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.window φ (T.existsMemAndBot (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := NSEq27.memAnd_range_and_tendsto_eq_gt_rel hA anti
  rw [NSEq27.existsMem_eq2 hS]
  exact ⟨hS, lim⟩
theorem memAnd_range_existsMem_range_and_tendsto_eq {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.MemAndMem2 (Set.range A) (T.existsMemAndBotDefSub (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.existsMemAndBotDefSub (Set.range A)) (T.window φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := NSEq27.memAnd_range_and_tendsto hA mono hU le
  rw [NSEq27.existsMem_eq hS]
  exact ⟨hS, lim⟩
end Closed2

end CoreLib
