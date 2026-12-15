import Arithmetic.ExplicitBounds.NSFinsetPrimesImp.AbsAtomEqGtOne
import Arithmetic.CoreLib.SubUnitFintype.SubUnitFintype

namespace ExplicitBounds2.NSFinsetPrimesImp
open CoreLib CoreLib.NSAbsFinEq CoreLib.JetTheory MetricCone ModularVal

theorem globalSystem58 : GlobalSystemDegreeFnSub := by
  intro A d U U' hU hU'
  have h := d.aux214 hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at h
  have hs := d.nonpos _ (GlobalSystem.struct42 hU hU')
  have hi := d.nonpos _ (GlobalSystem.struct43 hU hU')
  have h0 : 0 ≤ sumPrimesLog A U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  unfold sumPrimesLog at h0 ⊢
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem globalSystem20 : GlobalSystemDegreeFnImp2 := by
  intro A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨h6, ha⟩ := hx
    refine ⟨h6, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨oneEqAnd, natDegreeLe2⟩ := ih hx.1
    obtain ⟨wz, x2⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := globalSystem58 A d _ _ oneEqAnd wz
    refine ⟨GlobalSystem.struct42 oneEqAnd wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((absAtomEqGtOne y + absAtomEqGtOne z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨oneEqAnd, natDegreeLe2⟩ := ih hx.1
    obtain ⟨wz, x2⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := globalSystem58 A d _ _ oneEqAnd wz
    refine ⟨GlobalSystem.struct43 oneEqAnd wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((absAtomEqGtOne y + absAtomEqGtOne z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem log_le_log2 (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (mod_cast P.2.two_le)

private theorem mul_log_le_log {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) : η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (log_le_log2 P) h.le hη.le (Real.log_natCast_nonneg _)

theorem finsetPrimes : FinsetPrimesImp := by
  classical
  intro s f X η hf hX hη
  refine ⟨s.filter (η < f ·), Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ (mul_pos hη (Real.log_pos one_lt_two)), ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun P hP => mul_log_le_log hη P (Finset.mem_filter.1 hP).2).trans
      (le_trans ?_ hX)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (hf P hP)
  · exact not_lt.1 fun h => hP (Finset.mem_filter.2 ⟨hPs, h⟩)

theorem primesImp : PrimesImpZero := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc))).subset
      fun P hP => not_lt.2 (mul_log_le_log hη P hP)
  obtain ⟨B, -, hB, hP⟩ := finsetPrimes hfin.toFinset f X η (fun P _ => hf P)
    ((hs.sum_le_tsum _ fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (hf P)).trans hX) hη
  exact ⟨B, hB, fun P h8 => not_lt.1 fun h => not_lt.2 (hP P (hfin.mem_toFinset.2 h) h8) h⟩

private theorem aux350 {α : Type} {q : α → Prop} : ∀ {x : Term α}, x.AllAtoms q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => aux350 (x := x) h.1
  | .inf x _, h => aux350 (x := x) h.1

private theorem absAtom_add_absAtom_add (A : GlobalSystem) (d : DegreeFn A) {α : Type} (f : α → A.M.Sub Unit)
    (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (y z : Term α)
    (hy : y.AllAtoms (fun a => A.Struct70 (f a) ∧ -D ≤ d.deg (f a)))
    (hz : z.AllAtoms (fun a => A.Struct70 (f a) ∧ -D ≤ d.deg (f a)))
    (hN : ((absAtomEqGtOne y + absAtomEqGtOne z : ℕ) : ℝ) ≤ N)
    (ihy : (absAtomEqGtOne y : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((absAtomEqGtOne y : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → absAtomEq A P f y ≤ ((absAtomEqGtOne y : ℝ) - 1) * η)
    (ihz : (absAtomEqGtOne z : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((absAtomEqGtOne z : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → absAtomEq A P f z ≤ ((absAtomEqGtOne z : ℝ) - 1) * η) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        (((absAtomEqGtOne y + absAtomEqGtOne z : ℕ) : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → absAtomEq A P f y + absAtomEq A P f z +
        A.relInclOfToReal P (y.eval f) (z.eval f) ≤ (((absAtomEqGtOne y + absAtomEqGtOne z : ℕ) : ℝ) - 1) * η := by
  push_cast at hN ⊢
  have ny : (0 : ℝ) ≤ absAtomEqGtOne y := Nat.cast_nonneg _
  have nz : (0 : ℝ) ≤ absAtomEqGtOne z := Nat.cast_nonneg _
  obtain ⟨x3, x4, hy'⟩ := ihy (by linarith)
  obtain ⟨x5, x6, hz'⟩ := ihz (by linarith)
  obtain ⟨oneEqAnd, natDegreeLe2⟩ := globalSystem20 A d α f D y hy
  obtain ⟨wz, x2⟩ := globalSystem20 A d α f D z hz
  obtain ⟨-, hi, -, -⟩ := globalSystem58 A d _ _ oneEqAnd wz
  have x7 := mul_le_mul_of_nonneg_right hN hD
  obtain ⟨x8, x9, ho⟩ := primesImp (fun P => A.relInclOfToReal P (y.eval f) (z.eval f))
    (4 + N * (D + 4)) η (fun P => ENNReal.toReal_nonneg) (NSMemAnd.summable_primes_eq_gt2 d oneEqAnd wz)
    (by unfold sumPrimesLog at hi; linarith) hη
  refine ⟨x3 ∪ x5 ∪ x8, ?_, fun P hP => ?_⟩
  · have hc : ((x3 ∪ x5 ∪ x8).card : ℝ) ≤ x3.card + x5.card + x8.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith
  · simp only [Finset.mem_union, not_or] at hP
    linarith [hy' P hP.1.1, hz' P hP.1.2, ho P hP.2]

private theorem absAtom_le_absAtom_sub (A : GlobalSystem) (d : DegreeFn A) {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : Term α)
    (hx : x.AllAtoms (fun a => A.Struct70 (f a) ∧ -D ≤ d.deg (f a))) (hN : (absAtomEqGtOne x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((absAtomEqGtOne x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → absAtomEq A P f x ≤ ((absAtomEqGtOne x : ℝ) - 1) * η := by
  induction x with
  | atom a => exact ⟨∅, by simp [absAtomEqGtOne], fun P _ => by simp [absAtomEqGtOne, absAtomEq]⟩
  | sup y z ih ih' =>
    exact absAtom_add_absAtom_add A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)
  | inf y z ih ih' =>
    exact absAtom_add_absAtom_add A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)

theorem globalSystem41 : GlobalSystemDegreeFnImpSubUnit := by
  intro A d α f D η x hx hη
  obtain ⟨a, h6, ha⟩ := aux350 hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ h6]
  obtain ⟨B, hB, hP⟩ :=
    absAtom_le_absAtom_sub A d f D η _ hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ absAtomEqGtOne x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (absAtomEqGtOne x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (by positivity) (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end ExplicitBounds2.NSFinsetPrimesImp
