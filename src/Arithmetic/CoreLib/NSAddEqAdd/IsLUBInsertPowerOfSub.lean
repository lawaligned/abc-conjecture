module

public import Arithmetic.CoreLib.NSAddEqAdd.RelEqOfRealSub
import Arithmetic.CoreLib.TendstoEqGtDiv

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib.NSAddEqAdd2
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def eq33 (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.powerOf (-a) (T.o.pow ι)) ((fun b => T.powerOf (-b) (A b)) '' Set.Iic c)

theorem mem_upperBounds_iff_powerOf {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (eq33 A a c) ↔ T.powerOf (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.powerOf (-b) (A b) ≤ U := by
  simp only [eq33, mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Iic]

theorem powerOf_sub_pow_mem (hA : ∀ b, T.MemAndLe (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.powerOf (-d) (T.o.pow ι) ∈ upperBounds (eq33 A a c) :=
  mem_upperBounds_iff_powerOf.2 ⟨powerOf_le_powerOf2 (neg_le_neg ha) mem54, fun b hb =>
    ((powerOf_le_powerOf_iff _ (hA b).1 mem54).2 (hA b).2.1).trans (powerOf_le_powerOf2 (neg_le_neg (hb.trans hc)) mem54)⟩

theorem isLUB6 (hA : ∀ b, T.MemAndLe (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (eq33 A a c) N := by
  refine isLUB3 ?_ (Set.mem_insert _ _) (powerOf_mem _ (T.mem_unit ι))
    (powerOf_sub_pow_mem hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [powerOf_pow_mem3 _, T.fintypeMemPowerOf _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem monotone12 (hN : ∀ c, IsLUB (eq33 A a c) (N c)) : Monotone N := fun _ y h =>
  (hN _).mono (hN y) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem ofReal_sub_mul_le (hA : ∀ b, T.MemAndLe (A b)) (hN : ∀ c, IsLUB (eq33 A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.fn262 (A y)) ≤ T.rel (N y) (N x) := by
  rw [← rel_powerOf_eq_ofReal_mul (hA y) (sub_nonneg.2 h), ← rel_powerOf_pow_eq_rel_powerOf (hA y) (sub_nonneg.2 h),
    ← rel_powerOf_eq (-y) (hA y).1 (powerOf_pow_mem3 _), powerOf_pow_eq_powerOf_pow, show -y + (y - x) = -x by ring]
  exact (T.rel_le_rel7 ((mem_upperBounds_iff_powerOf.1 (hN y).1).2 y le_rfl) _).trans
    (T.rel_le_rel3 _ ((hN x).2 (powerOf_sub_pow_mem hA hx le_rfl)))

theorem rel_le_ofReal_sub_mul (hA : ∀ b, T.MemAndLe (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (eq33 A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.fn262 (A x)) := by
  obtain ⟨h₁, h₂⟩ := mem_upperBounds_iff_powerOf.1 (hN x).1
  have le : N y ≤ N x ⊔ T.powerOf (-y) (A x) := by
    refine (hN y).2 (mem_upperBounds_iff_powerOf.2 ⟨le_sup_of_le_left h₁, fun b hb => ?_⟩)
    rcases le_total b x with hbx | hbx
    · exact le_sup_of_le_left (h₂ b hbx)
    · exact le_sup_of_le_right
        (((powerOf_le_powerOf_iff _ (hA b).1 (hA x).1).2 (anti hbx)).trans (powerOf_le_powerOf2 (neg_le_neg hb) (hA x).1))
  rw [← rel_powerOf_eq_ofReal_mul (hA x) (sub_nonneg.2 h), ← rel_powerOf_eq (-y) (hA x).1 (T.fintypeMemPowerOf _ _ (hA x).1),
    ← powerOf_add_powerOf _ _ (hA x).1, show -y + (y - x) = -x by ring]
  exact (T.rel_le_rel7 le _).trans ((T.rel_eq_rel11 _ _).trans_le (T.rel_le_rel3 _ (h₂ x le_rfl)))

theorem antitone_eq_gt (hA : ∀ b, T.MemAndLe (A b)) (anti : Antitone A) : Antitone fun b => T.fn262 (A b) :=
  fun x _ h => le258 (hA x).2.1 (anti h) zero_le_one

theorem eq_mul_card_add (hA : ∀ b, T.MemAndLe (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (eq33 A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toSubUnitFintype.fn269 (N c) = a * Fintype.card ι + ∫ b in a..c, T.fn262 (A b) := by
  have start : N a = T.powerOf (-a) (T.o.pow ι) :=
    le_antisymm ((hN a).2 (powerOf_sub_pow_mem hA le_rfl le_rfl)) ((hN a).1 (Set.mem_insert _ _))
  have main := sub_eq_integral (V := fun c => T.toSubUnitFintype.fn269 (N c)) (antitone_eq_gt hA anti) hc
    fun x y hx h => by
      have h₁ := ofReal_sub_mul_le hA hN hx h
      have h₂ := rel_le_ofReal_sub_mul hA anti hN h
      rw [rel_eq_ofReal_sub2 (hL y) (hL x) (monotone12 hN h)] at h₁ h₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (le215 (hL y) (hL x) (monotone12 hN h)))).1 h₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 h₂⟩
  rw [start, powerOf_eq_sub_mul _ (T.mem_unit ι), SubUnitFintype.eq_zero109] at main
  linarith
end Window

theorem integral_eq {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in a..0, (if b < 0 then m else 0) = ∫ _ in a..0, m :=
    intervalIntegral.integral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun b hb hb' => by
      rw [Set.uIoc_of_le ha] at hb'
      exact ite_eq_left (lt_of_le_of_ne hb'.2 hb))
  have h₂ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ _ in (0 : ℝ)..c, (0 : ℝ) :=
    intervalIntegral.integral_congr fun b hb => by
      rw [Set.uIcc_of_le hc] at hb
      exact ite_eq_right hb.1.not_gt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) anti.intervalIntegrable anti.intervalIntegrable,
    h₁, h₂]
  simp

theorem isLUB_insert_powerOf_sub (hA : ∀ b, T.MemAndLe (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.fn262 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.powerOf (-a) (T.o.pow ι)) (Set.range fun b => T.powerOf (-b) (A b))) M ∧
      T.toSubUnitFintype.fn269 M = ∫ b in Set.Ioi a, (T.fn262 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using isLUB6 hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun x y h => by
    by_cases hy : y < 0
    · simp [hy, h.trans_lt hy]
    · simp only [hy, ite_false]
      positivity
  have lim := intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop
  obtain ⟨M, hM, lub, fn269⟩ := isLUB_range_and_eq (a := fun j : ℕ => N j) (fun j => hL j)
    ((monotone12 hN).comp Nat.mono_cast) (lim.congr fun j => by
      rw [eq_mul_card_add hA anti hL hN (ha.trans j.cast_nonneg), intervalIntegral.integral_sub
        (antitone_eq_gt hA anti).intervalIntegrable step.intervalIntegrable, integral_eq ha j.cast_nonneg step]
      ring)
  refine ⟨M, hM, ⟨?_, fun U hU => lub.2 (Set.forall_mem_range.2 fun j => (hN j).2
    (upperBounds_mono_set (Set.insert_subset_insert (Set.image_subset_range _ _)) hU))⟩, fn269⟩
  rintro _ (rfl | ⟨b, rfl⟩)
  · exact ((hN (0 : ℕ)).1 (Set.mem_insert _ _)).trans (lub.1 ⟨0, rfl⟩)
  · exact ((mem_upperBounds_iff_powerOf.1 (hN ⌈b⌉₊).1).2 b (Nat.le_ceil b)).trans (lub.1 ⟨_, rfl⟩)

theorem memAnd_range_eq_gt_powerOf_sub_and (hA : ∀ b, T.MemAndLe (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.fn262 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.MemAndMem2 (Set.range fun b => T.powerOf (-b) (A b)) n ∧
      T.toSubUnitFintype.fn269 n = ∫ b, (T.fn262 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hL hM fn269 using fun k : ℕ => isLUB_insert_powerOf_sub hA anti int (neg_nonpos.2 k.cast_nonneg)
  simp only [neg_neg] at hM
  have up : ∀ k b, T.powerOf (-b) (A b) ≤ M k := fun k b => (hM k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have a4 : Antitone M := fun k k' h => (hM k').2 <| by
    rintro _ (rfl | ⟨b, rfl⟩)
    exacts [(powerOf_le_powerOf2 (Nat.cast_le.2 h) mem54).trans ((hM k).1 (Set.mem_insert _ _)), up k b]
  have lim := (aecover_Ioi (μ := volume) (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).integral_tendsto_of_countably_generated int
  obtain ⟨n, hn, h6, x2⟩ := isGLB_range_and_eq hL a4 (lim.congr fun k => (fn269 k).symm)
  refine ⟨n, hn, ⟨T.fintypeLe ι hn, Set.forall_mem_range.2 fun b => h6.2 (Set.forall_mem_range.2 fun k => up k b),
    fun B hB le => le272 (T.fintypeLe ι hn) hB fun k => (h6.1 ⟨k, rfl⟩).trans ((hM k).2 ?_)⟩, x2⟩
  rintro _ (rfl | hb)
  exacts [le_sup_right, le_sup_of_le_left (le _ hb)]

end CoreLib.NSAddEqAdd2
