module

public import Arithmetic.CoreLib.Networks.IsBoundedRange

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace CoreLib.Networks.NSAbsDirProj

theorem integral_dirProj_eq_zero (p : Plane) (a b : ℝ) :
    ∫ θ in a..b, dirProj θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  unfold dirProj
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul, integral_const_mul, integral_cos,
    integral_sin]

theorem integral_zero_mul_dirProj (p : Plane) : ∫ θ in (0 : ℝ)..2 * π, dirProj θ p = 0 := by
  simp [integral_dirProj_eq_zero]

theorem integral_zero_dirProj_eq (p : Plane) : ∫ θ in (0 : ℝ)..π, dirProj θ p = 2 * p 1 := by
  rw [integral_dirProj_eq_zero]; simp; ring

theorem integral_mul_dirProj_eq (p : Plane) : ∫ θ in π..2 * π, dirProj θ p = -(2 * p 1) := by
  rw [integral_dirProj_eq_zero]; simp; ring

theorem dirProj_eq_norm_mul (d : Plane) : ∃ φ : ℝ, ∀ θ, dirProj θ d = ‖d‖ * sin (θ - φ) := by
  let z : ℂ := ⟨d 1, -d 0⟩
  have hz : ‖z‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_zero]
    congr 1
    simp only [z]; ring
  refine ⟨z.arg, fun θ => ?_⟩
  have h1 : ‖d‖ * cos z.arg = d 1 := hz ▸ Complex.norm_mul_cos_arg z
  have h2 : ‖d‖ * sin z.arg = -d 0 := hz ▸ Complex.norm_mul_sin_arg z
  rw [sin_sub, dirProj]
  linear_combination -sin θ * h1 + cos θ * h2

theorem integral_add_abs_dirProj (d : Plane) (a : ℝ) : ∫ θ in a..a + π, |dirProj θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := dirProj_eq_norm_mul d
  have hper : Function.Periodic (fun θ => |dirProj θ d|) π := fun θ => by
    simp only [dirProj_add_eq_sub, abs_neg]
  rw [hper.intervalIntegral_add_eq a φ]
  have x2 : ∫ θ in φ..φ + π, |dirProj θ d| = ∫ θ in φ..φ + π, ‖d‖ * sin (θ - φ) := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    simp only [hφ]
    exact abs_of_nonneg (mul_nonneg (norm_nonneg d)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])))
  rw [x2, integral_const_mul, integral_comp_sub_right (fun x => sin x) φ, integral_sin]
  simp; ring

theorem integral_add_max_dirProj (p q : Plane) (a : ℝ) :
    ∫ θ in a..a + π, max (dirProj θ p) (dirProj θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have hmax : ∀ θ, max (dirProj θ p) (dirProj θ q) = (dirProj θ (p + q) + |dirProj θ (p - q)|) / 2 := fun θ => by
    rw [dirProj_add_eq_dirProj, dirProj_sub_eq_dirProj]
    rcases le_total (dirProj θ p) (dirProj θ q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [hmax]
  rw [intervalIntegral.integral_div, integral_add ((continuous_eq_gt_dirProj _).intervalIntegrable _ _)
    ((continuous_eq_gt_dirProj _).abs.intervalIntegrable _ _), integral_add_abs_dirProj, integral_dirProj_eq_zero, dist_eq_norm,
    sin_add_pi, cos_add_pi, PiLp.add_apply, PiLp.add_apply]
  ring

theorem integral_zero_mul_max (p q : Plane) :
    ∫ θ in (0 : ℝ)..2 * π, max (dirProj θ p) (dirProj θ q) = 2 * dist p q := by
  have hc : Continuous fun θ => max (dirProj θ p) (dirProj θ q) :=
    (continuous_eq_gt_dirProj p).max (continuous_eq_gt_dirProj q)
  have h1 := integral_add_max_dirProj p q 0
  have h2 := integral_add_max_dirProj p q π
  rw [zero_add] at h1
  rw [two_mul π, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable _ _), h1, h2]
  simp; ring

theorem mul_eq_integral_add {K : Set Plane} (hK : IsBounded K) (a : ℝ) :
    2 * mul6 K = (∫ θ in a..a + π, fn191 K θ) + ∫ θ in a + π..a + π + π, fn191 K θ := by
  have hc := continuous7 hK
  have h := (periodic_mul K).intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), mul6, h, add_assoc,
    ← two_mul π]
  ring

theorem mul_eq_integral_zero {K : Set Plane} (hK : IsBounded K) :
    2 * mul6 K = ∫ θ in (0 : ℝ)..0 + π, (fn191 K θ + fn191 K (θ + π)) := by
  have hc := continuous7 hK
  rw [mul_eq_integral_add hK 0, integral_add (hc.intervalIntegrable _ _)
    ((hc.comp' (continuous_add_const π)).intervalIntegrable _ _), integral_comp_add_right (fn191 K) π]

theorem integral_le_integral {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) : ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem integral_eq_integral2 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr fun θ hθ => h θ (Set.uIcc_of_le hab ▸ hθ)

theorem sub_mul_le_integral2 {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using integral_le_integral hab continuous_const hf h

theorem mul_le_mul_add_mul {K K' : Set Plane} (hK : IsBounded K) (hK' : IsBounded K') (p : Plane) (δ : ℝ)
    (h : ∀ θ, fn191 K θ ≤ fn191 K' θ + dirProj θ p + δ) : mul6 K ≤ mul6 K' + π * δ := by
  have hc := continuous7 hK'
  have hp := continuous_eq_gt_dirProj p
  have hint := integral_le_integral two_pi_pos.le (continuous7 hK) ((hc.fun_add hp).fun_add continuous_const)
    fun θ _ => h θ
  rw [integral_add ((hc.fun_add hp).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _), integral_zero_mul_dirProj,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  unfold mul6
  linarith

theorem mul_sub_mul_le_mul_sub_mul {A B C D : Set Plane} (hA : IsBounded A) (hB : IsBounded B) (hC : IsBounded C)
    (hD : IsBounded D) (h : ∀ θ, fn191 A θ - fn191 B θ ≤ fn191 C θ - fn191 D θ) : mul6 A - mul6 B ≤ mul6 C - mul6 D := by
  have hint := integral_le_integral two_pi_pos.le ((continuous7 hA).fun_sub (continuous7 hB))
    ((continuous7 hC).fun_sub (continuous7 hD)) fun θ _ => h θ
  rw [integral_sub ((continuous7 hA).intervalIntegrable _ _) ((continuous7 hB).intervalIntegrable _ _),
    integral_sub ((continuous7 hC).intervalIntegrable _ _) ((continuous7 hD).intervalIntegrable _ _)] at hint
  unfold mul6
  linarith

end CoreLib.Networks.NSAbsDirProj
