import Arithmetic.ExplicitBounds.NSAbsLeCoefficient.SumMemSupportCoeffMul

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2 MvPolynomial

theorem aux314 {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    |((evalDefMvPolynomial (NSAbsLeCoefficient.sumMemSupportCoeffMul d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := by
  have h8 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : evalDefMvPolynomial (NSAbsLeCoefficient.sumMemSupportCoeffMul d f) x y ≠ 0 :=
      NSAbsLeCoefficient.evalDef_sumMem_ne_zero hfd hd hirr x y hy.ne'
  have h6 : 1 ≤ coefficientNorm f := by
    rw [← NSAbsLeCoefficient.sumMem_eq_coefficientNorm d f]
    apply NSAbsLeCoefficient.one_le6
    intro h
    apply hF0
    rw [h]
    simp [evalDefMvPolynomial]
  have h9 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have h10 : |α| ≤ coefficientNorm f := NSAbsLeCoefficient.abs_le_coefficientNorm hfd (by omega) h8 h6 h9
  have hrR : |(x : ℝ) / y| ≤ coefficientNorm f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := NSAbsLeCoefficient.aux183 hfd
      (by linarith : (1 : ℝ) ≤ coefficientNorm f + 1) hrR (by linarith : |α| ≤ coefficientNorm f
      + 1)
  rw [h9, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have fn94 := NSAbsLeCoefficient.evalDef_sumMem_eq_pow (K := ℝ) hfd.le x y hY.ne'
  rw [fn94, abs_mul, abs_pow, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)

theorem one_div_mul_coefficientNorm {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    1 / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * (y : ℝ) ^ d) ≤ |α - x / y| := by
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : evalDefMvPolynomial (NSAbsLeCoefficient.sumMemSupportCoeffMul d f) x y ≠ 0 :=
      NSAbsLeCoefficient.evalDef_sumMem_ne_zero hfd hd hirr x y hy.ne'
  have h6 : 1 ≤ coefficientNorm f := by
    rw [← NSAbsLeCoefficient.sumMem_eq_coefficientNorm d f]
    apply NSAbsLeCoefficient.one_le6
    intro h
    apply hF0
    rw [h]
    simp [evalDefMvPolynomial]
  have h8 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h9 : 0 < (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * (y : ℝ) ^ d := by
    have : (0 : ℝ) < coefficientNorm f + 1 := by linarith
    have : (0 : ℝ) < coefficientNorm f := by linarith
    positivity
  have h10 : (1 : ℝ) ≤ |((evalDefMvPolynomial (NSAbsLeCoefficient.sumMemSupportCoeffMul d f) x y : ℤ) : ℝ)| := by
    have := Int.one_le_abs hF0
    rw [← Int.cast_abs]
    exact_mod_cast this
  rw [div_le_iff₀ h9]
  calc (1 : ℝ) ≤ |((evalDefMvPolynomial (NSAbsLeCoefficient.sumMemSupportCoeffMul d f) x y : ℤ) : ℝ)| := h10
    _ ≤ (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) :=
        aux314 hfd hd hirr hα hy h1
    _ = |α - x / y| * ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * (y : ℝ) ^ d) := by ring

end ExplicitBounds2.RothTheorem2
