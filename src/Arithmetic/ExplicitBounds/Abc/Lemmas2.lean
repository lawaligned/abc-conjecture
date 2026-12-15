import Arithmetic.ExplicitBounds.Abc.Lemmas3
import Arithmetic.CoreLib.IntegralPowMulGaussianReal

section

noncomputable section
namespace ExplicitBounds2.Abc.NSAddMulSqrt
open CoreLib

theorem integralPow_eq : integralPowGaussianReal = 3 := by
  have h := CoreLib.integral_pow_mul_gaussianReal 2
  norm_num [Nat.doubleFactorial] at h
  simpa [CoreLib.integralPowGaussianReal] using h

theorem add_mul_sqrt_integralPow : (3 + 4 * √integralPowGaussianReal) * Real.pi ≤ 2000 := by
  rw [integralPow_eq]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four
                             Real.pi_pos.le (by norm_num)
  linarith

theorem struct19 {A : GlobalSystem} (d : DegreeFn A) : d.Struct65 2000 :=
  struct25 d add_mul_sqrt_integralPow (by norm_num)

end ExplicitBounds2.Abc.NSAddMulSqrt
