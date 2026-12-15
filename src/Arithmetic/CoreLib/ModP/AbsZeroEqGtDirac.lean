module

public import Arithmetic.CoreLib.ModP.RealIcoEqStep

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace CoreLib.ModP.NSPred6

def Pred16 (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem Pred16.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : Pred16 ν g m) (le : g' ≤ g) : Pred16 ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith))).trans (h a)

theorem ico_add_eq_integral (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν (Set.ext fun y => ?_)
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem Pred16.pred29 {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : Pred16 ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : Pred16 (μ ∗ ν) g m := fun a => by
  rw [ico_add_eq_integral]
  simpa using lintegral_mono (μ := μ) fun x => h (a - x)

theorem Pred16.pred_oneZero_mul_one {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : Pred16 ν (2 * c) m) :
    Pred16 (ν ∗ oneZero (c * (1 / 2))) c (m / 2) := fun a => by
  have split : ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + c)) + ν (Ico (a + c * (1 / 2)) (a + c * (1 / 2) + c)) =
      ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + 2 * c)) := by
    rw [show a + c * (1 / 2) = a - c * (1 / 2) + c by ring, ← measure_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith), add_assoc, two_mul]
  rw [Measure.conv_comm, ico_add_eq_integral, oneZero, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, sub_neg_eq_add, split, one_div, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_div_right (h _) 2

def absZeroEqGtDirac (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => absZeroEqGtDirac c n ∗ oneZero (c n * (1 / 2))

instance isProbabilityMeasureAbsZeroInst (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (absZeroEqGtDirac c n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
  | n + 1 => have := isProbabilityMeasureAbsZeroInst c n; inferInstanceAs (IsProbabilityMeasure (absZeroEqGtDirac c n ∗ _))

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (h6 : ∀ n, 2 * c (n + 1) ≤ c n)
include pos h6

theorem pred_absZero_mul_inv (n : ℕ) : Pred16 (absZeroEqGtDirac c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => exact fun _ => by simpa using prob_le_one
  | succ n ih => exact pow_succ (2⁻¹ : ℝ≥0∞) n ▸ (ih.pred_oneZero_mul_one (pos n)).mono (h6 n)

theorem pred_absZero_mul_inv_pow {n m : ℕ} (h : n ≤ m) : Pred16 (absZeroEqGtDirac c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact pred_absZero_mul_inv pos h6 n
  | succ m _ ih => rw [absZeroEqGtDirac, Measure.conv_comm]; exact ih.pred29 _
end CoreLib.ModP.NSPred6
