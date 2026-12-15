module

public import Arithmetic.CoreLib.ProjLine.TheoremImpStep
public import Arithmetic.CoreLib.LatticeSystem.BotSubMapEndEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSStruct6
variable {K : Type} [Field K] {M : FinSystem.{0} K} {z z' : M.F} {R : ℕ}

theorem step_eq_top2 (hz : IntegralIn z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_le_iff.1 (hz.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem step_eq_bot (hz : IntegralIn z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans hz.2.2.le)

theorem iSup_mem_ioi_sub (hz : IntegralIn z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    refine z.anti (Int.cast_le.2 ?_)
    have : -⌈a⌉ < ⌈b⌉ := Int.lt_ceil.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])
    omega
  · rw [Set.mem_Ioi]
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem lawOn_one_div_eq (hz : IntegralIn z R) (m : ℤ) : z.lawOn {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have ceil : ⌈(m : ℝ) - 1 / 2⌉ = m := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  have step : z.step (m - 1 / 2) = z.step m := by rw [hz.1, ceil]
  refine ⟨measure_mono_null (t := Set.Ici ((m : ℝ) - 1 / 2) \ Set.Ici m) ?_ ?_, step⟩
  · rintro _ rfl
    exact ⟨le_rfl, by simp⟩
  · rw [← measureReal_eq_zero_iff, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      RFiltration.real_ici_eq_step, RFiltration.real_ici_eq_step, step, sub_self]

variable (h : RFiltration.Opposite z z') (hz : IntegralIn z R)
include h hz

theorem isCompl_step_sub2 (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) :=
  iSup_mem_ioi_sub hz a ▸ h.symm.isCompl_step_iSup_mem_ioi_sub_step a

theorem integralIn11 : IntegralIn z' R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h₁ := FinSystem.dimOf_add_dimOf_eq (isCompl_step_sub2 h hz a)
    have h₂ := FinSystem.dimOf_add_dimOf_eq (isCompl_step_sub2 h hz (⌈a⌉ : ℤ))
    rw [Int.ceil_intCast] at h₂
    exact (ModularVal.eq179 (z'.anti (Int.le_ceil a)) (by rw [FinSystem.eq_dimOf, FinSystem.eq_dimOf]; linarith)).symm
  · have := isCompl_step_sub2 h hz (-R : ℤ)
    rw [Int.ceil_intCast, step_eq_bot hz (by omega)] at this
    simpa using eq_top_of_isCompl_bot this
  · have := isCompl_step_sub2 h hz (R + 1 : ℤ)
    rw [Int.ceil_intCast, step_eq_top2 hz (by omega)] at this
    simpa using eq_bot_of_isCompl_top this

theorem isCompl_step_one_sub (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := isCompl_step_sub2 h hz (1 - m : ℤ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

omit h hz in
structure Struct45 (z z' : M.F) (R : ℕ) (e : ℤ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Prop where
  opposite2 : RFiltration.Opposite z z'
  int : IntegralIn z R
  idem : ∀ m, e m * e m = e m
  aux23 : ∀ m : ℤ, mapEnd (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, mapEnd (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem struct46 : ∃ e, Struct45 z z' R e := by
  choose e idem aux23 ker using fun m => mul_eq_and_mapEnd (isCompl_step_one_sub h hz m)
  exact ⟨e, h, hz, idem, aux23, ker⟩

omit h hz
def fn237 (e : ℤ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (m : ℤ) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := e m - e (m + 1)

namespace Struct45
variable {e : ℤ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (c : Struct45 z z' R e)
include c

theorem one_sub_mul_one (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem mapEnd_one_sub_add (m : ℤ) : mapEnd (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem mul_eq10 {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (top_sub_unit_mapEnd (c.idem l)).1 (by rw [c.aux23, c.aux23]; exact z.anti (Int.cast_le.2 hl))

theorem mul_eq5 {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have := (top_sub_unit_mapEnd (f := 1 - e l) (c.one_sub_mul_one m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm

theorem eq_zero98 {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  top_sub_unit_mapEnd_eq_bot_iff.1 ((c.aux23 m).trans (step_eq_bot c.int hm))

theorem eq_one12 {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (top_sub_unit_mapEnd_eq_bot_iff.1 ((c.ker m).trans (step_eq_bot (integralIn11 c.opposite2 c.int) (by omega))))).symm

theorem mul_eq12 {l m : ℤ} (hl : l ≤ m) : e l * fn237 e m = fn237 e m := by
  rw [fn237, mul_sub, c.mul_eq10 hl, c.mul_eq10 (by omega)]

theorem mul_eq_zero17 {l m : ℤ} (hl : m < l) : e l * fn237 e m = 0 := by
  rw [fn237, mul_sub, c.mul_eq5 hl.le, c.mul_eq5 (by omega), sub_self]

theorem mul_eq13 {l m : ℤ} (hl : l ≤ m) : fn237 e m * e l = fn237 e m := by
  rw [fn237, sub_mul, c.mul_eq5 hl, c.mul_eq5 (by omega)]

theorem mul_eq_zero18 {l m : ℤ} (hl : m < l) : fn237 e m * e l = 0 := by
  rw [fn237, sub_mul, c.mul_eq10 hl.le, c.mul_eq10 (by omega), sub_self]

theorem mul_eq14 (m : ℤ) : fn237 e m * fn237 e m = fn237 e m := by
  rw [fn237.eq_1 e m, sub_mul, ← fn237, c.mul_eq12 le_rfl, c.mul_eq_zero17 (by omega), sub_zero]

theorem mul_eq_zero15 {l m : ℤ} (hl : l ≠ m) : fn237 e l * fn237 e m = 0 := by
  rw [fn237.eq_1 e l, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.mul_eq12 hl.le, c.mul_eq12 (by omega), sub_self]
  · rw [c.mul_eq_zero17 hl, c.mul_eq_zero17 (by omega), sub_self]

theorem sum_mem_icc_sub_eq_one : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, fn237 e m = 1 := by
  have h6 : ∀ n : ℤ, -(R : ℤ) - 1 ≤ n → ∑ m ∈ Finset.Icc (-(R : ℤ)) n, fn237 e m = 1 - e (n + 1) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, c.eq_one12 (by omega), sub_self]
    | succ n hn ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih, fn237]
      abel
  rw [h6 R (by omega), c.eq_zero98 (by omega), sub_zero]

theorem mapEnd_top_eq_step (m : ℤ) : mapEnd (fn237 e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have eqGt_zero_one_eqGt : e m * (1 - e (m + 1)) = fn237 e m := by rw [mul_sub, mul_one, c.mul_eq10 (by omega), fn237]
  rw [← c.aux23, ← c.mapEnd_one_sub_add, top_sub_mapEnd_top (c.idem m) (c.one_sub_mul_one _), eqGt_zero_one_eqGt]
  rw [eqGt_zero_one_eqGt, sub_mul, one_mul, c.mul_eq5 (by omega), fn237]

theorem mapEnd_top_sub_unit {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → fn237 e i * f = 0) :
    mapEnd f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (mapEnd (fn237 e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.sum_mem_icc_sub_eq_one, Finset.sum_mul]
  refine mapEnd_sum_mem_le fun i _ => ?_
  by_cases hi : p i
  · exact (top_sub_mapEnd_mul_le_top_sub _ _).trans (le_iSup₂_of_le i hi le_rfl)
  · rw [hf i hi, mapEnd_zero_eq_bot]
    exact bot_le

theorem step_eq_iSup_ge (m : ℤ) : z.step m = ⨆ i ≥ m, (mapEnd (fn237 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.aux23]
    exact c.mapEnd_top_sub_unit fun i hi => c.mul_eq_zero18 (not_le.1 hi)
  · rw [c.mapEnd_top_eq_step]
    exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem step_sub_eq_iSup (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (mapEnd (fn237 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.mapEnd_one_sub_add]
    exact c.mapEnd_top_sub_unit fun i hi => by rw [mul_sub, mul_one, c.mul_eq13 (by omega), sub_self]
  · rw [c.mapEnd_top_eq_step]
    exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem pred_iff_mapEnd_le (S : M.Sub Unit) : RFiltration.Pred37 z z' S ↔ ∀ m, S.mapEnd (e m) ≤ S := by
  simp only [c.opposite2.pred_iff2, mapEnd_le_iff_eq (c.idem _), c.aux23, c.ker]
  refine ⟨fun hS m => ?_, fun hS a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · have := hS _ (lawOn_one_div_eq c.int m).1
    have fn230 := (lawOn_one_div_eq (integralIn11 c.opposite2 c.int) (1 - m)).2
    rwa [(lawOn_one_div_eq c.int m).2, show -((m : ℝ) - 1 / 2) = (1 - m : ℤ) - 1 / 2 by push_cast; ring, fn230] at this
  · refine (hS ⌈a⌉).le.trans (sup_le_sup (c.int.1 a ▸ le_rfl) (inf_le_inf_left S (z'.anti ?_)))
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem pred_iff2 (S : M.Sub Unit) : RFiltration.Pred37 z z' S ↔ ∀ m, S.mapEnd (fn237 e m) ≤ S := by
  rw [c.pred_iff_mapEnd_le]
  refine ⟨fun hS m => (mapEnd_le4 _ _ S).trans (sup_le (hS _) (hS _)), fun hS m => ?_⟩
  rw [← mul_one (e m), ← c.sum_mem_icc_sub_eq_one, Finset.mul_sum]
  refine mapEnd_sum_mem_le fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.mul_eq12 hi]
    exact hS i
  · rw [c.mul_eq_zero17 hi, mapEnd_zero_eq_bot]
    exact bot_le
end Struct45

end ProjLine.NSStruct6
end CoreLib
