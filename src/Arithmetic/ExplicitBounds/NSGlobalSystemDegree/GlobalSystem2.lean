import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.SubLogMul
import Arithmetic.CoreLib.Closed.LimUnderInclOfStep
import Arithmetic.CoreLib.GlobalSystem.EqIntegralInclOfStep

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSGlobalSystemDegree
open CoreLib CoreLib.GlobalSystem MetricCone

private theorem indic_eq_inclOf {A : GlobalSystem} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q}
    (hn : (A.pl q).fn269 n = 0) : (A.pl q).b (RFiltration.indic T) n = A.inclOfOneDef q T n := by
  have e : (fun a => A.inclOfOneDef q ((RFiltration.indic T).step a) n) =
      (Set.Ioc 0 1).indicator fun _ => A.inclOfOneDef q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [RFiltration.indic_step_eq_top T h₀, inclOf_top_sub_eq q hn,
        Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [RFiltration.indic_step_eq T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [RFiltration.indic_step_eq_bot T h₁, inclOf_bot_sub_eq q n,
        Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  have fin : (Set.range (RFiltration.indic T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [RFiltration.indic_step_eq_top T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [RFiltration.indic_step_eq T h₀ h₁]
    · simp [RFiltration.indic_step_eq_bot T h₁]
  rw [eq_integral_inclOf_step q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp

private theorem zero_eq_zero16 {A : GlobalSystem} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).smulEq 0 0 (0 : A.M.F) n
  rwa [RFiltration.aux_zero_eq2, MetricCone.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem globalSystem21 : GlobalSystemDegreeFnPrimesEqZero := by
  intro A d q n n' hn hn'
  have h6 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := Closed2.TotalOfEqOne.aux295 (T := (A.pl q).T) (A.fintypeSubMemAnd q T).1 n n'
    simp only [def3, inclOfOneDef]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg h6]
    exact mul_le_mul_of_nonneg_left h h6
  · have h := ((A.pl q).of_dist_le y 0).2.2.2.2 n n' hn hn'
    rw [zero_eq_zero16, zero_eq_zero16, sub_zero, sub_zero, RFiltration.zero_rFiltration_average_eq] at h
    simp only [subLogMul]
    rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg h6, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h h6
  · have h := ((A.pl q).of_dist_le (RFiltration.indic S) (RFiltration.indic T)).2.2.2.2 n PosPath.o hn (A.pl q).eq_zero109
    rw [(A.pl q).eq_zero91, (A.pl q).eq_zero91, sub_zero, sub_zero, indic_eq_inclOf q S hn,
      indic_eq_inclOf q T hn] at h
    have hc : dist (RFiltration.indic S).average2 (RFiltration.indic T).average2 ≤ √(ModularVal.spread S T) := by
      refine (RFiltration.dist_average_le_dist_average (A.pl q).totalOf_eq_one _ _).trans_eq ?_
      rw [← RFiltration.dist_indic_pow_eq_spread, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.zero_le2 hy
    have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl q).abs_le_mul_dist y n)) h6
    simp only [subLogMul]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).dist_pow_le_dist_of_inner__average y w).1 h6
    simp only [subLogMul]
    linarith

theorem globalSystem60 : GlobalSystemDegreeFnPrimes2 := by
  intro A d q n hn
  have h6 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR h8 h9 hy hz => ?_⟩
  · have hD := d.smul_eq_mul2 c 0 (RFiltration.indic T)
    have hb := (A.pl q).smulEq c 0 (RFiltration.indic T) n
    rw [RFiltration.aux_zero_eq2] at hD hb
    simp only [subLogMul, def3, hD, hb, d.indic_eq_sub_deg, indic_eq_inclOf q T hn]
    ring
  · have hy' : StepEqStep y 1 R := stepEq_one_iff_integralIn.2 hy
    have hz' : StepEqStep z 1 R := stepEq_one_iff_integralIn.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) h8 h9 hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.add_sub_along_le one_pos h8 h9 hy' hz' q n hn) h6
    have part := (d.summable_primes_eq_gt_log_mul_along one_pos h8 h9 hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (zero_le_along ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [DegreeFn.addSubSum] at box
    simp only [mul_add, mul_sub] at col
    simp only [subLogMul]
    linarith

end ExplicitBounds2.NSGlobalSystemDegree
