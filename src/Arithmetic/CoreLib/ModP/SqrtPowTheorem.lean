module

public import Arithmetic.CoreLib.ConvexityImports

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.FintypeZeroIsValidImp
open MetricCone

variable {ι : Type} [Fintype ι]

def sqrtPowTheorem (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)

theorem zero_le_sqrtPow (f : ι → ℝ) : 0 ≤ sqrtPowTheorem f := Real.sqrt_nonneg _

theorem sqrtPow_pow_eq_pow (f : ι → ℝ) : sqrtPowTheorem f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)

theorem sqrtPow_le {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : sqrtPowTheorem f ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩

theorem sqrtPow_le_sqrtPow {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : sqrtPowTheorem f ≤ sqrtPowTheorem g :=
  Real.sqrt_le_sqrt (Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2)

theorem sqrtPow_eq_gt_eq [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : sqrtPowTheorem (fun _ : ι => c) = c := by
  rw [sqrtPowTheorem, Fintype.expect_const, Real.sqrt_sq hc]

theorem sqrtPow_eq_gt_mul {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : sqrtPowTheorem (fun i => c * f i) = c * sqrtPowTheorem f := by
  simp only [sqrtPowTheorem, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem sqrtPow_eq_gt_add (f g : ι → ℝ) : sqrtPowTheorem (fun i => f i + g i) ≤ sqrtPowTheorem f + sqrtPowTheorem g := by
  refine sqrtPow_le (add_nonneg (zero_le_sqrtPow f) (zero_le_sqrtPow g)) ?_
  have cs : (𝔼 i, f i * g i) ≤ sqrtPowTheorem f * sqrtPowTheorem g := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (zero_le_sqrtPow f) (zero_le_sqrtPow g))).2
    rw [mul_pow, sqrtPow_pow_eq_pow, sqrtPow_pow_eq_pow]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ f g
  simp only [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect, sqrtPow_pow_eq_pow]
  linarith

theorem sqrtPow_le_sqrtPow_add [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : sqrtPowTheorem f ≤ sqrtPowTheorem g + (c + sqrtPowTheorem e) :=
  calc sqrtPowTheorem f ≤ sqrtPowTheorem fun i => g i + (c + e i) := sqrtPow_le_sqrtPow h₀ h
    _ ≤ sqrtPowTheorem g + sqrtPowTheorem fun i => c + e i := sqrtPow_eq_gt_add _ _
    _ ≤ sqrtPowTheorem g + (sqrtPowTheorem (fun _ : ι => c) + sqrtPowTheorem e) := by gcongr; exact sqrtPow_eq_gt_add _ _
    _ = sqrtPowTheorem g + (c + sqrtPowTheorem e) := by rw [sqrtPow_eq_gt_eq hc]

end CoreLib.ModP.FintypeZeroIsValidImp
