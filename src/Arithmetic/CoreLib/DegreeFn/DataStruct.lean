module

public import Arithmetic.CoreLib.DegreeFn.SumMemPadicValInt
import Arithmetic.CoreLib.NSStruct.EqBoxProdPullbackCastMat

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace DegreeFn
variable {A : GlobalSystem} (d : DegreeFn A)

theorem dataStruct2 : ∀ᶠ C in atTop, d.Data2StructOne C := by
  obtain ⟨C₁, star, hC₁⟩ := (d.dataFin5.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, fn231, hC₂⟩ := (d.dataFin8.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, arg43, arg41⟩ := d.prodOne_boxProd_powSub_le
  filter_upwards [eventually_ge_atTop (C₁ + 8 * C₂ + 2 * C₃ + 329)] with C hC a b c E R₀ R₁ ν ha hab add field42 hR₀ hR₁
    fin range eqGt15 off
  have h : NSStruct.Struct44 a b c E R₀ R₁ ν := ⟨ha, hab, add, field42, hR₀, hR₁, fin, range, eqGt15, off⟩
  have eq_add := h.eq_add
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have tower2 := arg41 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at tower2
  have above := h.fn216 d star
  have below := h.fn45 d tower2
  have sections := fn231 h.aux17 ν (2 * E.eq_add) (by rw [h.eqAdd_eq_mul3]; omega)
  simp only [NSStruct.Struct44.aux17, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degAddSum ν (h.aux17.fn138 (2 * E.eq_add)) at sections
  have m₁ := NSStruct.mulLog_le_mul_mul_mul (m := 2 * E.eq_add + 2 * R₁) (n := E.eq_add) (by omega) (by nlinarith)
  have m₂ := NSStruct.mulLog_le_mul_mul_mul (m := 4 * R₀ + 3) (n := E.eq_add) (by omega) (by nlinarith)
  have m₃ := NSStruct.mulLog_le_mul_mul_mul (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.eq_add + 2 * R₁)) (n := E.eq_add) (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.eq_add := by exact_mod_cast (by omega : R₀ ≤ E.eq_add)
  have n₁ : (R₁ : ℝ) ≤ E.eq_add := by exact_mod_cast (by omega : R₁ ≤ E.eq_add)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.eq_add : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have eqGt23 : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * mulLogMul (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := zero_le_mulLog (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left eqGt23 hC₁
  have e₆ := mul_le_mul_of_nonneg_left eqGt23 hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith

end DegreeFn
end CoreLib
