module

public import Arithmetic.CoreLib.Closed.PowerOfZeroEq
import Arithmetic.CoreLib.NSAddEqAdd.IsLUBInsertPowerOfSub
import Arithmetic.CoreLib.NSAddEqAdd.RelPowerOfPowEqRelWindowAdd

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity NSAddEqAdd2
set_option warn.classDefReducibility false
universe u

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convexOn (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.fn87 S) :=
  NSAddEqAdd2.convexOn hS ho
private theorem MemAndLe.rel_powerOf_pow_eq_ofReal_mul (h : T.MemAndLe S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.powerOf φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.fn262 S) :=
  (rel_powerOf_pow_eq_rel_powerOf h hφ).trans (rel_powerOf_eq_ofReal_mul h hφ)
private theorem zero_le38 (S : T.Sub ι) : 0 ≤ T.fn262 S := ENNReal.toReal_nonneg
private theorem memAnd (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ} (h : ∀ φ, 0 ≤ φ → T.fn87 S φ = φ * r) :
    T.MemAndLe S := by
  have hr : fn258 T S = r := tendsto_nhds_unique (tendsto_eq_gt_div11 hS ho)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => ?_⟩
  have le : T.powerOf t S ≤ S ⊓ T.powerOf t (T.o.pow ι) := le_inf (T.zeroLeImpFintypeMem t ht S hS) ((powerOf_le_powerOf_iff t hS mem54).2 ho)
  have e := T.rel_add le inf_le_left
  rw [T.fintypeSubRelEqRel, rel_powerOf_eq_ofReal hS ho ht, ← ofReal_eq_rel ho ht, h t ht, hr] at e
  exact le_antisymm (T.strict ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (by rw [← e, add_zero]))) le
theorem eq_mul_of_memAnd_iff (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.MemAndLe S ↔ ∀ φ, 0 ≤ φ → T.fn87 S φ = φ * T.fn262 S :=
  ⟨fun h φ hφ => by rw [fn87, h.rel_powerOf_pow_eq_ofReal_mul hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (zero_le38 S))],
    memAnd hS ho⟩
theorem memAnd_pow_pow : T.MemAndLe (T.o.pow ι) ∧ T.fn262 (T.o.pow ι) = Fintype.card ι :=
  ⟨⟨mem54, le_rfl, fun t ht => inf_eq_right.2 (T.zeroLeImpFintypeMem t ht _ mem54)⟩, by
    rw [fn262, rel_pow_powerOf_pow zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]⟩
theorem memAnd_bot_sub_bot_sub : T.MemAndLe (⊥ : T.Sub ι) ∧ T.fn262 (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun t _ => by rw [bot_inf_eq, powerOf_bot_sub_eq_bot]⟩, by
    rw [fn262, T.rel2 bot_le, ENNReal.toReal_zero]⟩
theorem MemAndLe.aux41 (h : T.MemAndLe S) (h' : T.MemAndLe S') : T.MemAndLe (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [powerOf_eq_powerOf2 t h.1 h'.1, ← h.2.2 t ht, ← h'.2.2 t ht, inf_inf_distrib_right]⟩
theorem MemAndLe.field52 (h : T.MemAndLe S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.MemAndLe B) :
    T.MemAndLe (S ⊓ B.pullback g) := by
  refine ⟨T.field52 g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.powerOf t (T.o.pow ι) ≤ (T.powerOf t (T.o.pow κ)).pullback g := by
    rw [← LatticeSystem.Sub.map_le_iff_le_pullback, ← powerOf_map_eq_powerOf_map t g mem54]
    exact (powerOf_le_powerOf_iff t (T.fintypeMatrixMemMapMem g _ mem54) mem54).2 (map_le_pow g le_rfl)
  rw [powerOf_pullback_eq_powerOf t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, LatticeSystem.Sub.pullback_eq_pullback, ← inf_assoc, inf_right_comm S,
    inf_eq_left.2 (inf_le_left.trans (inf_le_right.trans le))]
theorem MemAndLe.oplus (h : T.MemAndLe S) {B : T.Sub κ} (hB : T.MemAndLe B) :
    T.MemAndLe (S.oplus B) ∧ T.fn262 (S.oplus B) = T.fn262 S + T.fn262 B := by
  have e : ∀ t, T.powerOf t (T.o.pow (ι ⊕ κ)) = (T.powerOf t (T.o.pow ι)).oplus (T.powerOf t (T.o.pow κ)) := fun t => by
    rw [LatticeSystem.Sub.pow_eq_pow_oplus_pow, powerOf_oplus_eq_powerOf t mem54 mem54]
  refine ⟨⟨T.fintypeMemOplus S h.1 B hB.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [LatticeSystem.Sub.pow_eq_pow_oplus_pow]
    exact LatticeSystem.Sub.oplus_le_oplus h.2.1 hB.2.1
  · rw [e, LatticeSystem.Sub.oplus_eq_oplus2, h.2.2 t ht, hB.2.2 t ht, powerOf_oplus_eq_powerOf t h.1 hB.1]
  · rw [fn262, e, T.rel_oplus_eq_rel, ENNReal.toReal_add (rel_powerOf_pow_ne h.2.1 zero_le_one)
      (rel_powerOf_pow_ne hB.2.1 zero_le_one), fn262, fn262]
private theorem MemAndLe.rel_window_eq_ofReal_mul_sub (h : T.MemAndLe S) (h' : T.MemAndLe S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.window φ S') = ENNReal.ofReal (φ * (T.fn262 S - T.fn262 S')) := by
  have e := rel_powerOf_pow_eq_rel_window_add le φ
  rw [h.rel_powerOf_pow_eq_ofReal_mul hφ, h'.rel_powerOf_pow_eq_ofReal_mul hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (zero_le38 S')), e,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem MemAndLe.eq135 (h : T.MemAndLe S) (h' : T.MemAndLe S') (le : S ≤ S') (e : T.fn262 S' ≤ T.fn262 S) : S = S' :=
  le_antisymm le <| le272 h'.1 h.1 fun φ => T.strict <| by
    rw [h'.rel_window_eq_ofReal_mul_sub h le φ.cast_nonneg]
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos φ.cast_nonneg (sub_nonpos.2 e))
theorem MemAndLe.rel_powerOf_eq (h : T.MemAndLe S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.powerOf t S) = ENNReal.ofReal (t * T.fn262 S) := rel_powerOf_eq_ofReal_mul h ht
theorem MemAndLe.rel_window_le_ofReal_mul (h : T.MemAndLe S) (h' : T.MemAndLe S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.window φ S') ≤ ENNReal.ofReal (φ * (T.fn262 S - T.fn262 (S ⊓ S'))) :=
  (T.rel_le_rel3 S (sup_le_sup_right inf_le_right _)).trans_eq (h.rel_window_eq_ofReal_mul_sub (h.aux41 h') inf_le_left hφ)

private theorem memAnd_range_ge_zero (hS : S ∈ T.C ι) :
    T.MemAndMem2 (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.powerOf (-t) S) (T.eq2 S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.eq2 S) (T.window φ (T.o.pow ι ⊓ T.powerOf (-t) S))) atTop (𝓝 0) :=
  memAnd_range_existsMem_range_and_tendsto_eq (fun _ => (T.C ι).inf_mem mem54 (T.fintypeMemPowerOf _ S hS))
    (fun _ _ h => inf_le_inf_left _ (powerOf_le_powerOf2 (neg_le_neg (NNReal.coe_le_coe.2 h)) hS)) mem54 fun _ => inf_le_left
private theorem rel_powerOf_pow_eq (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.eq2 S) (T.powerOf φ (T.o.pow ι)) = T.rel S (T.powerOf φ S) := by
  have lim := ((memAnd_range_ge_zero hS).2 φ).add ((tendsto_eq_gt_atTop_rel_powerOf hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) lim
  rw [Function.comp_apply, eq_rel_pow_powerOf hS]
  exact rel_powerOf_pow_eq_rel_window_add ((memAnd_range_ge_zero hS).1.2.1 _ ⟨t, rfl⟩) φ
private theorem eq492 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.fn262 (T.eq2 S) = fn258 T S := by
  rw [fn262, rel_powerOf_pow_eq hS ho zero_le_one, fn258]
theorem memAnd_and_le_and2 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.MemAndLe (T.eq2 S) ∧ S ≤ T.eq2 S ∧
    Tendsto (fun φ => T.fn87 S φ / φ) atTop (𝓝 (T.fn262 (T.eq2 S))) := by
  obtain ⟨mem, up, least⟩ := (memAnd_range_ge_zero hS).1
  refine ⟨memAnd mem (least _ mem54 (Set.forall_mem_range.2 fun _ => inf_le_left)) (r := fn258 T S)
    fun φ hφ => ?_, le_trans ?_ (up _ ⟨0, rfl⟩), eq492 hS ho ▸ tendsto_eq_gt_div11 hS ho⟩
  · rw [fn87, rel_powerOf_pow_eq hS ho hφ, rel_powerOf_eq_ofReal hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (zero_le32 S))]
  · simpa only [NNReal.coe_zero, neg_zero, powerOf_zero_eq2 hS, le_inf_iff, le_refl, and_true] using ho
theorem le221 (hS : S ∈ T.C ι) (h' : T.MemAndLe S') (le : S ≤ S') : T.eq2 S ≤ S' := by
  refine (memAnd_range_ge_zero hS).1.2.2 S' h'.1 (Set.forall_mem_range.2 fun t => ?_)
  have ht := T.fintypeMemPowerOf (-t) S hS
  rw [← powerOf_le_powerOf_iff t ((T.C ι).inf_mem mem54 ht) h'.1, powerOf_eq_powerOf2 t mem54 ht, ← powerOf_add_powerOf _ _ hS, add_neg_cancel,
    powerOf_zero_eq2 hS, ← h'.2.2 t t.2, inf_comm]
  exact inf_le_inf_right _ le
theorem eq431 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.eq2 (S ⊓ S') = T.eq2 S ⊓ T.eq2 S' := by
  obtain ⟨p, le, -⟩ := memAnd_and_le_and2 hS ho
  obtain ⟨p', le', -⟩ := memAnd_and_le_and2 hS' ho'
  have hi := (T.C ι).inf_mem hS hS'
  refine (memAnd_and_le_and2 hi (inf_le_left.trans ho)).1.eq135 (p.aux41 p') (le221 hi (p.aux41 p') (inf_le_inf le le')) ?_
  have e := add_eq_add20 p.1 p.2.1 p'.1 p'.2.1
  rw [← eq457 p, ← eq457 p', eq492 hS ho, eq492 hS' ho', ← add_eq_add20 hS ho hS' ho'] at e
  rw [eq492 hi (inf_le_left.trans ho), eq457 (p.aux41 p')]
  linarith [le188 ((T.C ι).sup_mem hS hS') ((T.C ι).sup_mem p.1 p'.1) (sup_le p.2.1 p'.2.1) (sup_le_sup le le')]
theorem map_eq_map12 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.eq2 ((T.eq2 S).map g) = T.eq2 (S.map g) := by
  obtain ⟨p, le, -⟩ := memAnd_and_le_and2 hS ho
  obtain ⟨q, le', -⟩ := memAnd_and_le_and2 (T.fintypeMatrixMemMapMem g _ p.1) (map_le_pow g p.2.1)
  have hg := T.fintypeMatrixMemMapMem g S hS
  refine ((memAnd_and_le_and2 hg (map_le_pow g ho)).1.eq135 q (le221 hg q ((LatticeSystem.Sub.map_le_map2 g le).trans le')) ?_).symm
  have e := eq_map_add_pullback g p.1 p.2.1
  rw [← eq457 p, eq492 hS ho, eq_map_add_pullback g hS ho] at e
  rw [eq492 hg (map_le_pow g ho), eq492 (T.fintypeMatrixMemMapMem g _ p.1) (map_le_pow g p.2.1)]
  linarith [le188 (pullback_bot_mem g hS) (pullback_bot_mem g p.1) (inf_le_left.trans p.2.1) (inf_le_inf_right _ le)]
theorem eq_map_add_pullback_bot (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.fn262 (T.eq2 S) = T.fn262 (T.eq2 (S.map g)) + T.fn262 (T.eq2 (S ⊓ LatticeSystem.Sub.pullback g ⊥)) := by
  rw [eq492 hS ho, eq492 (T.fintypeMatrixMemMapMem g S hS) (map_le_pow g ho), eq492 (pullback_bot_mem g hS) (inf_le_left.trans ho),
    eq_map_add_pullback g hS ho]
theorem add_eq_add22 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.fn262 (T.eq2 (S ⊔ S')) + T.fn262 (T.eq2 (S ⊓ S')) = T.fn262 (T.eq2 S) + T.fn262 (T.eq2 S') := by
  rw [eq492 hS ho, eq492 hS' ho', eq492 ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    eq492 ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho), add_eq_add20 hS ho hS' ho']

theorem memAnd_range_eq_gt_powerOf_sub_and {A : ℝ → T.Sub ι} (hA : ∀ b, T.MemAndLe (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.fn262 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.MemAndMem2 (Set.range fun b => T.powerOf (-b) (A b)) n ∧
      T.toSubUnitFintype.fn269 n = ∫ b, (T.fn262 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  NSAddEqAdd2.memAnd_range_eq_gt_powerOf_sub_and hA anti int
set_option linter.unusedVariables false in
theorem isLUB_range_eq_gt {A : ℝ → T.Sub ι} (hA : ∀ b, T.MemAndLe (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.MemAndMem2 (Set.range fun b => T.powerOf (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.powerOf (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := isLUB3 (Set.forall_mem_range.2 fun b => T.fintypeMemPowerOf (-b) _ (hA b).1)
    (φ := -b) ⟨b, by rw [← hb]⟩ hn h.2.1
  exact ⟨h.2.1, fun U hU => (h.2.2 N (T.fintypeLe ι hN) lub.1).trans (lub.2 hU)⟩
end Closed2

end CoreLib
