module

public import Arithmetic.CoreLib.Networks.IntegralAddAbsDirProj

@[expose] public section

open Finset Real
noncomputable section
namespace CoreLib.NSAbsSumMem.NSPred
open Networks Networks.NSAbsDirProj

private theorem eq114 (f : Plane →L[ℝ] ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ ∀ p, f p = r * dirProj θ p := by
  let z : ℂ := ⟨f !₂[1, 0], f !₂[0, 1]⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun p => ?_⟩
  have hp : p = p 0 • !₂[1, 0] + p 1 • !₂[0, 1] := by
    ext i
    fin_cases i <;> simp
  have h0 : ‖z‖ * cos z.arg = f !₂[1, 0] := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = f !₂[0, 1] := Complex.norm_mul_sin_arg z
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, ← h0, ← h1, dirProj, smul_eq_mul, smul_eq_mul]
  ring

theorem mem_convexHull {K : Set Plane} (hK : K.Finite) {p : Plane}
    (h : ∀ θ, ∃ q ∈ K, dirProj θ p ≤ dirProj θ q) : p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hf, hu⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ K) (hK.isCompact_convexHull ℝ).isClosed hp
  obtain ⟨r, θ, hr, hθ⟩ := eq114 f
  obtain ⟨q, hq, hpq⟩ := h θ
  have := hf q (subset_convexHull ℝ K hq)
  rw [hθ] at this hu
  linarith [mul_le_mul_of_nonneg_left hpq hr]

theorem continuous_eq_gt_sum (n : ℕ) (e : ℕ → Plane) : Continuous fun θ => ∑ i ∈ range n, |dirProj θ (e i)| :=
  continuous_finsetSum _ fun i _ => (continuous_eq_gt_dirProj (e i)).abs

theorem integral_zero_add_sum (n : ℕ) (e : ℕ → Plane) :
    ∫ θ in (0 : ℝ)..0 + π, ∑ i ∈ range n, |dirProj θ (e i)| = 2 * ∑ i ∈ range n, ‖e i‖ := by
  rw [intervalIntegral.integral_finsetSum fun i _ => (continuous_eq_gt_dirProj (e i)).abs.intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun i _ => integral_add_abs_dirProj (e i) 0

theorem continuous_eq_gt_add {K : Set Plane} (hK : Bornology.IsBounded K) :
    Continuous fun θ => fn191 K θ + fn191 K (θ + π) :=
  (continuous7 hK).add ((continuous7 hK).comp (continuous_add_const π))

theorem sum_mem_range_norm {K : Set Plane} (hK : Bornology.IsBounded K) {n : ℕ} {e : ℕ → Plane}
    (h : ∀ φ, ∑ i ∈ range n, |dirProj φ (e i)| ≤ 2 * (fn191 K φ + fn191 K (φ + π))) :
    ∑ i ∈ range n, ‖e i‖ ≤ 2 * mul6 K := by
  have hint := integral_le_integral (a := 0) (b := 0 + π) (by linarith [pi_pos]) (continuous_eq_gt_sum n e)
    (continuous_const.fun_mul (continuous_eq_gt_add hK)) fun θ _ => h θ
  rw [integral_zero_add_sum, intervalIntegral.integral_const_mul, ← mul_eq_integral_zero hK] at hint
  linarith

theorem mul_le_sum_mem {K : Set Plane} (hK : Bornology.IsBounded K) {n : ℕ} {e : ℕ → Plane} {δ : ℝ}
    (h : ∀ φ, 2 * (fn191 K φ + fn191 K (φ + π)) ≤ ∑ i ∈ range n, |dirProj φ (e i)| + δ) :
    2 * mul6 K ≤ ∑ i ∈ range n, ‖e i‖ + π * δ / 2 := by
  have hint := integral_le_integral (a := 0) (b := 0 + π) (by linarith [pi_pos])
    (continuous_const.fun_mul (continuous_eq_gt_add hK)) ((continuous_eq_gt_sum n e).fun_add continuous_const)
    fun θ _ => h θ
  rw [intervalIntegral.integral_add ((continuous_eq_gt_sum n e).intervalIntegrable _ _) intervalIntegrable_const,
    integral_zero_add_sum, intervalIntegral.integral_const_mul, ← mul_eq_integral_zero hK,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  linarith

end CoreLib.NSAbsSumMem.NSPred
