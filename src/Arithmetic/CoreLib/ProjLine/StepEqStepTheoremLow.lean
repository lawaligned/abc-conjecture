module

public import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ProjLine.NSStepEqStep
open MetricCone RFiltration
variable {L : Type*} [ValLattice L] {z z' : RFiltration L}

def StepEqStepTheoremLow (z : RFiltration L) : Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)

theorem StepEqStepTheoremLow.aux241 (h : StepEqStepTheoremLow z) {R : ℕ} (low : z.step (-R) = ⊤) (high : z.step (R + 1) = ⊥) :
    Eq5 z R where
  low a ha := top_unique (low.ge.trans (z.anti ha))
  high a ha := by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans high.le)

theorem StepEqStepTheoremLow.iSup_step_sub_eq (h : StepEqStepTheoremLow z) (h' : StepEqStepTheoremLow z') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ (inf_le_inf (h a).le ?_))
    (iSup_le fun a => le_iSup_of_le (a : ℝ) (inf_le_inf_left _ ?_))
  · have : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉ := by
      have := Int.ceil_add_le (c - a) a
      rw [sub_add_cancel] at this
      linarith
    rw [h' (c - a)]
    exact z'.anti (Int.cast_le.2 this)
  · rw [h' (c - a), Int.ceil_sub_intCast]

theorem StepEqStepTheoremLow.step_eq_step7 (h : StepEqStepTheoremLow z) (h' : StepEqStepTheoremLow z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  rw [RFiltration.step_eq_step7]
  simp only [h.iSup_step_sub_eq h']
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · obtain ⟨c', low, high⟩ := exists_between (show (⌈c⌉ : ℝ) - 1 < c by linarith [Int.ceil_lt_add_one c])
    have statement_eq : ⌈c'⌉ = ⌈c⌉ := Int.ceil_eq_iff.2 ⟨low, high.le.trans (Int.le_ceil c)⟩
    exact iInf₂_le_of_le c' high (by rw [statement_eq])
  · exact Int.cast_le.2 (sub_le_sub_right (Int.ceil_mono (le_of_lt hc')) a)

theorem StepEqStepTheoremLow.box (h : StepEqStepTheoremLow z) (h' : StepEqStepTheoremLow z') : StepEqStepTheoremLow (z ⊞₂ z') := fun c => by
  rw [h.step_eq_step7 h', h.step_eq_step7 h', Int.ceil_intCast]

theorem add10 {R R' : ℝ} (h : Eq5 z R) (h' : Eq5 z' R') : Eq5 (z ⊞₂ z') (R + R') where
  low c hc := by
    have := step_le_step_add z z' (-R) (c + R)
    rwa [h.low _ le_rfl, h'.low _ (by linarith), inf_idem, top_le_iff, show -R + (c + R) = c by ring] at this
  high c hc := by
    obtain ⟨c', low, high⟩ := exists_between hc
    rw [RFiltration.step_eq_step7]
    refine bot_unique (iInf₂_le_of_le c' high (iSup_le fun a => ?_))
    rcases le_or_gt a R with ha | ha
    · rw [h'.high _ (by linarith), inf_bot_eq]
    · rw [h.high _ ha, bot_inf_eq]

private theorem div_eq_div (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ pos, div_le_iff₀ pos]
  exact_mod_cast Int.ceil_le (z := k * n)

theorem StepEqStepTheoremLow.trivObj : StepEqStepTheoremLow (0 : RFiltration L) := fun a => by
  simp only [zero_rFiltration_step_zero, Int.cast_nonpos, Int.ceil_nonpos]

theorem StepEqStepTheoremLow.smul (h : StepEqStepTheoremLow z) (n : ℕ) : StepEqStepTheoremLow ((n : ℝ≥0) • z) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, MetricCone.zero_ge_zero_smul]
    exact StepEqStepTheoremLow.trivObj
  · intro a
    have ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [smul_step_step ne, smul_step_step ne, h, h (_ / _), NNReal.coe_natCast, div_eq_div a hn]

theorem StepEqStepTheoremLow.aux30 (h : StepEqStepTheoremLow z) (q : ℤ) : StepEqStepTheoremLow (z.aux30 q) := fun a => by
  rw [aux_step_eq_step_sub, aux_step_eq_step_sub, h, Int.ceil_sub_intCast, Int.cast_sub]

private theorem integral_sub_eq_sum {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le : (m - (n + 1 : ℕ) : ℝ) ≤ m - n := by push_cast; linarith
    have cell : EqOn g (fun _ => g (m - n)) (Ioc (m - (n + 1 : ℕ) : ℝ) (m - n)) := fun a ha => by
      have : ⌈a⌉ = m - n := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      rw [hg a, this, Int.cast_sub, Int.cast_natCast]
    rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals (int _ (m - n)) (int _ _),
      add_comm, intervalIntegral.integral_of_le le, setIntegral_congr_fun measurableSet_Ioc cell,
      ← intervalIntegral.integral_of_le le]
    simp

theorem StepEqStepTheoremLow.inner__eq_sub_mul_average_add_sum (h : StepEqStepTheoremLow z) {R : ℕ} (hR : Eq5 z R) (y : RFiltration L) :
    inner_ z y = -R * y.average + ∑ i ∈ Finset.range (2 * R), inner_ (indic (z.step (R - i))) y := by
  have := integral_sub_eq_sum (g := fun a => inner_ (indic (z.step a)) y) (fun a => by rw [← h a])
    (intervalIntegrable_eq_gt_inner_ z y) R (2 * R)
  rw [inner__eq_sub_mul R.cast_nonneg (hR.low _ le_rfl) hR.high, ← Int.cast_natCast R, ← this]
  congr 2
  push_cast
  ring

theorem StepEqStepTheoremLow.inner__indic_eq2 (h : StepEqStepTheoremLow z) {R : ℕ} (hR : Eq5 z R) (S : L) :
    inner_ (indic S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  simp only [inner__eq_inner_ (indic S), h.inner__eq_sub_mul_average_add_sum hR, indic_average_eq, inner__indic_eq, inf_comm S]
  ring

theorem StepEqStepTheoremLow.average_eq2 (h : StepEqStepTheoremLow z) {R : ℕ} (hR : Eq5 z R) :
    z.average + R * totalOf L = ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
  simpa only [inner__indic_top_eq_average, top_inf_eq, totalOf] using h.inner__indic_eq2 hR ⊤

private theorem sum_mem_range_sum_mem_range_min (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have col : ∑ i ∈ Finset.range n, f (min i n) = ∑ i ∈ Finset.range n, f i :=
      Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have row : ∑ i ∈ Finset.range n, f (min n i) = ∑ i ∈ Finset.range n, f i := by simpa only [min_comm] using col
    have shift : ∑ i ∈ Finset.range n, (2 * ((n + 1 : ℕ) - i : ℝ) - 1) * f i =
        ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i + 2 * ∑ i ∈ Finset.range n, f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih, col, row, shift, min_self]
    push_cast
    ring

theorem StepEqStepTheoremLow.nrm_pow_eq (h : StepEqStepTheoremLow z) {R : ℕ} (hR : Eq5 z R) :
    nrm z ^ 2 = R ^ 2 * totalOf L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have meet : ∀ i k : ℕ, z.step (R - i) ⊓ z.step (R - k) = z.step (R - (min i k : ℕ)) := fun i k => by
    rcases le_total i k with hik | hik
    · rw [min_eq_left hik, inf_eq_left.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
    · rw [min_eq_right hik, inf_eq_right.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
  have eqGt8 : ∀ i : ℕ, inner_ (indic (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - (min i k : ℕ))) - R * val (z.step (R - i)) := fun i => by
    simp only [← meet, ← h.inner__indic_eq2 hR, add_sub_cancel_right]
  have split : ∑ i ∈ Finset.range (2 * R), (2 * ((2 * R : ℕ) - i : ℝ) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← inner__eq_nrm_pow2, h.inner__eq_sub_mul_average_add_sum hR]
  simp only [eqGt8, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_mem_range_sum_mem_range_min fun i => val (z.step (R - i)), split, ← h.average_eq2 hR]
  ring

end CoreLib.ProjLine.NSStepEqStep
