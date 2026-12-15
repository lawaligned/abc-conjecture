module

public import Arithmetic.CoreLib.PosPath.ContinuousEqGtShift
import Arithmetic.CoreLib.NSAbsSubAdd.TendstoEqGtIntegralZeroSubMul

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace CoreLib.NSAbsSubAdd
open PosPath ShiftLattice ModularVal
variable {L : Type*} [Lattice L] [ShiftLattice L]

theorem spread_shift_eq_spread (s : ℝ) (a b : L) : spread (ShiftLattice.shift s a) (ShiftLattice.shift s b) = spread a b := by
  rw [spread_eq_rel_add, spread_eq_rel_add, rel_shift_eq_rel, rel_shift_eq_rel]

theorem aux326 (a a' b b' : L) : |rel a b - rel a' b'| ≤ spread a a' + spread b b' := by
  have h₁ := rel_le_rel_add_rel a a' b
  have h₂ := rel_le_rel_add_rel a' b' b
  have h₃ := rel_le_rel_add_rel a' a b'
  have h₄ := rel_le_rel_add_rel a b b'
  rw [spread_eq_rel_add, spread_eq_rel_add, abs_le]
  constructor <;> linarith [zero_le_rel a a', zero_le_rel a' a, zero_le_rel b b', zero_le_rel b' b]

private theorem integrableOn_eq_gt_rel_shift_add_rel {A : ℕ → PosPath L} {a : L} (lim : Tendsto (fun n => spread (A n).pt a) atTop (𝓝 0))
    (H : PosPath L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (ShiftLattice.shift r a) + rel a (ShiftLattice.shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (ShiftLattice.shift r a) + rel a (ShiftLattice.shift r H.pt)) ≤ c / 2 := by
  refine integrable_and_integral_le (f := fun n r => fn87 H (A n) r + fn87 (A n) H r)
    (fun n => (integrableOn_ioi_zero3 ..).add (integrableOn_ioi_zero3 ..))
    (fun n r => add_nonneg (zero_le63 ..) (zero_le63 ..)) (fun r => Tendsto.add ?_ ?_)
    (hc.mono fun n hn => by rw [dist_pow_eq_integral_pow] at hn; linarith)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, fn87, spread_eq_zero, zero_add, spread_shift_eq_spread] using
      aux326 H.pt H.pt (ShiftLattice.shift r (A n).pt) (ShiftLattice.shift r a)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, fn87, spread_eq_zero, add_zero] using
      aux326 (A n).pt a (ShiftLattice.shift r H.pt) (ShiftLattice.shift r H.pt)

theorem dist_pow_le {A : ℕ → PosPath L} {B : PosPath L} (lim : Tendsto (fun n => spread (A n).pt B.pt) atTop (𝓝 0))
    (H : PosPath L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  have := (integrableOn_eq_gt_rel_shift_add_rel lim H hc).2
  rw [dist_pow_eq_integral_pow]
  simp only [fn87]
  linarith

theorem eq258 {A : ℕ → PosPath L} {a : L} (lim : Tendsto (fun n => spread (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : PosPath L, B.pt = a := by
  have chain : ∀ s, 0 ≤ s → a ≤ ShiftLattice.shift s a := fun s hs =>
    le160 (b := fun n => ShiftLattice.shift s (A n).pt) lim (by simpa only [spread_shift_eq_spread] using lim)
      (Eventually.of_forall fun n => (A n).chain s hs)
  have int := (integrableOn_eq_gt_rel_shift_add_rel lim o hc).1
  exact ⟨⟨a, chain, integrableOn_eq_gt_rel _ zeroLeImpBaseLe int fun r => le_add_of_nonneg_left (zero_le_rel ..),
    integrableOn_eq_gt_rel _ chain int fun r => le_add_of_nonneg_right (zero_le_rel ..)⟩, rfl⟩

theorem completeSpace : CompleteSpace (PosPath L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun A hA => ?_
  have x2 := Metric.cauchySeq_iff.1 hA
  obtain ⟨a, lim⟩ := aux363 (fun n => (A n).pt) fun ε hε => by
    have pos : 0 < √(rank L) + 1 := by positivity
    obtain ⟨k, hk⟩ := x2 (ε / (√(rank L) + 1)) (div_pos hε pos)
    refine ⟨k, fun m hm n hn => (spread_le ..).trans_lt ?_⟩
    have := (lt_div_iff₀ pos).1 (hk m hm n hn)
    linarith [dist_nonneg (x := A m) (y := A n)]
  obtain ⟨R, -, hR⟩ := hA.isBounded_range.subset_closedBall_lt 0 o
  obtain ⟨B, rfl⟩ := eq258 lim (c := R ^ 2) (Eventually.of_forall fun n =>
    pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall'.1 (hR (mem_range_self n))) 2)
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := x2 (ε / 2) (half_pos hε)
  refine ⟨k, fun n hn => ?_⟩
  have := dist_pow_le lim (A n) (c := (ε / 2) ^ 2) ((eventually_ge_atTop k).mono fun m hm =>
    pow_le_pow_left₀ dist_nonneg (hk n hn m hm).le 2)
  exact (le_of_sq_le_sq (by simpa using this) (half_pos hε).le).trans_lt (half_lt_self hε)

end CoreLib.NSAbsSubAdd
