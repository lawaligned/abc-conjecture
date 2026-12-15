import Arithmetic.CoreLib.DegreeFn.DataFinStructMul
import Arithmetic.CoreLib.DegreeFn.DataFin
import Arithmetic.CoreLib.NSDef.DistPushforwardEqOneNamespaceOnePowLeMul
import Arithmetic.CoreLib.DegreeFn.DataFin2
import Arithmetic.CoreLib.NSAuxTruncLe.PadicValIntMulMassSub
import Arithmetic.CoreLib.NSAuxTruncLe.SumMemRangeMulEqAdd
import Arithmetic.CoreLib.DegreeFn.SumMemPadicValInt
import Arithmetic.CoreLib.DegreeFn.DataStruct
import Arithmetic.CoreLib.NSStruct.EqBoxProdPullbackCastMat
import Arithmetic.CoreLib.DegreeFn.StructBoxProd
import Arithmetic.CoreLib.NSAbsLe.EqElimCastSucc
import Arithmetic.ExplicitBounds.Abc.DataFin2
import Arithmetic.ExplicitBounds.Abc.DataFin

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds2.Abc.NSAddMulSqrt
open CoreLib
open MetricCone Convexity
namespace DegreeFn
open CoreLib.DegreeFn
variable {A : GlobalSystem} (d : DegreeFn A)
theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.dataFin19 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (fn231 :
    d.DataFinLeMul C₀)
    (hC : 16 * C₀ + 416 ≤ C) : d.DataFinIsCoprimeOneImpRangeStep C := by
  intro k E p hp
  exact ⟨GlobalSystem.rangeStep_mass E.toData2 E.fin (NSDef3.one_ne_zero3 ℚ hp),
      NSDef3.dist_pushforwardEq_oneNamespace_one_pow_le_mul d E h₀ fn231 hC hp⟩


theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.dataFin21 {C : ℝ} (hC : 16 * 90 + 416 ≤
    C) : d.DataFinIsCoprimeOneImpRangeStep C :=
  ExplicitBounds2.Abc.NSAddMulSqrt.dataFin19 d (h₀ := by norm_num)
      (fn231 := ExplicitBounds2.Abc.NSAddMulSqrt.dataFin15 d
      (le_refl (90 : ℝ))) hC


theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.dataFin17 {C₀ C : ℝ} (hC₀ :
    d.DataFinLeMul C₀)
    (hC : C₀ + 96 ≤ C) : d.DataFinZeroOne C := by
  intro k E h₀
  exact ⟨NSAuxTruncLe.sumMemRangeMulEqAdd E, NSAuxTruncLe.zero_le_sumMem7 E, NSAuxTruncLe.sum_mem_sumMem_mul d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => NSAuxTruncLe.padicValInt_mul_mass_sub d E ℓ h₀ hu hoff fin hz⟩


theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.dataFin18 {C : ℝ} (hC : 90 + 96 ≤
    C) : d.DataFinZeroOne C :=
  ExplicitBounds2.Abc.NSAddMulSqrt.dataFin17 d (hC₀ :=
      ExplicitBounds2.Abc.NSAddMulSqrt.dataFin15 d
      (le_refl (90 : ℝ))) hC


theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.dataStruct3 {C₁ C₂ C₃ C : ℝ} (star :
    d.DataFinStructFin C₁)
    (hC₁ : 0 ≤ C₁) (fn231 : d.DataFinStructMul C₂) (hC₂ : 0 ≤ C₂) (arg43 : 0 ≤ C₃)
    (arg41 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.RangeStepFinite z → ProjLine.IntegralIn z R → 1 ≤ |x| →
      d.prodOneSubDimOf (GlobalSystem.boxProdEqGtStepSub z R) (powSubDef x R) ≤ z.average * Real.log |(x : ℝ)| + C₃ * R ^ 2 *
          Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.Data2StructOne C := by
  intro a b c E R₀ R₁ ν ha hab add field42 hR₀ hR₁
    fin range eqGt15 off
  have h : NSStruct.Struct44 a b c E R₀ R₁ ν := ⟨ha, hab, add, field42, hR₀, hR₁, fin, range, eqGt15, off⟩
  have eq_add := h.eq_add
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2
                                                 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have tower2 := arg41 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at tower2
  have above := h.fn216 d star
  have below := h.fn45 d tower2
  have sections := fn231 h.aux17 ν (2 * E.eq_add) (by rw [h.eqAdd_eq_mul3]; omega)
  simp only [NSStruct.Struct44.aux17, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degAddSum ν (h.aux17.fn138 (2 * E.eq_add)) at sections
  have m₁ := NSStruct.mulLog_le_mul_mul_mul (m := 2 * E.eq_add + 2 * R₁) (n := E.eq_add) (by omega) (by nlinarith)
  have m₂ := NSStruct.mulLog_le_mul_mul_mul (m := 4 * R₀ + 3) (n := E.eq_add) (by omega) (by nlinarith)
  have m₃ := NSStruct.mulLog_le_mul_mul_mul (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.eq_add + 2 * R₁)) (n := E.eq_add)
      (by omega) (by nlinarith)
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
  have eqGt23 : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) hL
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


theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.dataStruct4 {C : ℝ} (hC : 200 + 8 * 90
    + 2 * 160 + 329 ≤ C) :
    d.Data2StructOne C :=
  ExplicitBounds2.Abc.NSAddMulSqrt.dataStruct3 d (star :=
      ExplicitBounds2.Abc.NSAddMulSqrt.dataFin7 d
      (le_refl (200 :
          ℝ))) (hC₁ := by norm_num) (fn231 := ExplicitBounds2.Abc.NSAddMulSqrt.dataFin11 d
                                        (le_refl (90 : ℝ)))
      (hC₂ := by norm_num) (arg43 := by norm_num)
    (arg41 := fun _ _ _ hfin hz hx => NSAbsLe.prodOne_boxProd_powSub_le d hfin hz hx) hC

end DegreeFn
end ExplicitBounds2.Abc.NSAddMulSqrt
