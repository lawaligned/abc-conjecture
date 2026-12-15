import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
import Arithmetic.CoreLib.GlobalSystem.EqIntegralInclOfStep
import Arithmetic.CoreLib.IntegralPowGaussianReal
import Arithmetic.CoreLib.HasSumPrimesEqGt
import Arithmetic.CoreLib.DegreeFn.DataFinStructMul
import Arithmetic.CoreLib.NSFinMulTheorem.DistPushforwardEqOneNamespaceOne
import Arithmetic.CoreLib.SubUnitFintype.SubUnitFintype

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds2.Abc.NSAddMulSqrt
open CoreLib
open MetricCone Convexity
namespace DegreeFn
open CoreLib.DegreeFn
open GlobalSystem
variable {A : GlobalSystem} (d : DegreeFn A) {y z : A.M.F} {δ R : ℝ}
theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.varPath2 {C : ℝ} (hC : (3 + 4 *
    √integralPowGaussianReal) * Real.pi ≤ C) :
    d.VarPathCoordIdxZero C := by
  intro x δ θ hδ a hx
  have fin : A.RangeStepFinite (((A.F x).aux26 δ θ hδ).aux11 a) := by
    refine ⟨RFiltration.range_aux_step_finite _ θ hδ a, fun b => ?_⟩
    rw [RFiltration.aux_step_eq_le]
    split_ifs
    exacts [struct_top_sub, struct56 ⟨x, _, hx, rfl⟩, struct_bot_sub2]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.zero_le_norm hδ
  have bound : ∀ b, -d.deg ((((A.F x).aux26 δ θ hδ).aux11 a).step b) ≤
      (3 + 4 * √integralPowGaussianReal) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [RFiltration.aux_step_eq_le]
    split_ifs
    · rw [d.deg_top_sub_eq_zero, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toFieldSystem.dimOf_step_eq_gaussianReal_norm hx]
      refine binEntropy_gaussianReal_le_add x.zero_le_norm hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.deg_bot_sub_eq_zero, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrable_eq_gt_deg fin).neg
      ((integrable_eq_gt_one hs).const_mul _) bound
  rw [integral_const_mul, integral_one_add_div hs] at le
  rw [D, ← integral_neg, (A.toFieldSystem.average_eq_zero_eq hx).2]
  exact le.trans (by nlinarith)
theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.zeroLt27 {C : ℝ} (hC : 96 ≤
    C) : d.ZeroLtImp14 C := by
  intro y z δ R hδ hR x2 x3 hy hz
  have h := d.integral_step_add_integral hδ hR x2 x3 hy hz d.deg d.deg_bot_sub_eq_zero d.deg_top_sub_eq_zero (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.aux214 hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [addSubSum, D]
  linarith

end DegreeFn
namespace DegreeFn
open CoreLib.DegreeFn
open GlobalSystem
variable {A : GlobalSystem} (d : DegreeFn A)

private theorem mul_pow_mul_log_mul_le_mul {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.dataFin11 {C : ℝ} (hC : 90 ≤
    C) : d.DataFinStructMul C := by
  intro k E ν e he
  linarith [NSFinMulTheorem.sum_sub_subSum_sub E d ν he, mul_pow_mul_log_mul_le_mul hC E.H e]

private theorem sum_mem_relIncl_subSum_mul_log_le {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : Data2FinImpMatrixFin A k) (hR : 1 ≤ E.eq_add) {e : ℕ}
    (he : e ≤ 2 * E.eq_add + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.relInclOfMapCastMatInclOf P (NSFinMulTheorem.subSumFieldTheorem E e) (NSFinMulTheorem.fn245 E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add) := by
  have law := NSFinMulTheorem.sum_sub_add_sum E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (struct40 E.toData2 E.fin e), mul_pow_mul_log_mul_le_mul hC E.H E.eq_add]

theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.dataFin15 {C : ℝ} (hC : 90 ≤
    C) : d.DataFinLeMul C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.relInclOfMapCastMatInclOf P (NSFinMulTheorem.subSumFieldTheorem E e) (NSFinMulTheorem.fn245 E e),
      fun _ => ENNReal.toReal_nonneg,
    (sum_mem_relIncl_subSum_mul_log_le d) hC E hR he, fun P E' h => NSFinMulTheorem.dimOf_sub_dimOf_le_relIncl_subSum E d h e⟩
  have law := NSFinMulTheorem.sum_sub_add_sum E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [mul_pow_mul_log_mul_le_mul hC E.H E.eq_add]

theorem _root_.ExplicitBounds2.Abc.NSAddMulSqrt.dataFin16 {C : ℝ} (hC : 90 ≤ C) :
    d.DataFinExistsPrimes C := by
  intro k E
  refine ⟨NSFinMulTheorem.fn198 E, NSFinMulTheorem.zero_le44 E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => NSFinMulTheorem.nrm_pow_eq_nrm_pow_add_mul E h hp hp',
        fun p hp => NSFinMulTheorem.dist_pushforwardEq_oneNamespace_one E h hp⟩⟩
  have h6 := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (NSFinMulTheorem.le_mul17 E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at h6
  rw [Finset.sum_comm] at h6
  refine h6.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      (sum_mem_relIncl_subSum_mul_log_le d) hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end DegreeFn
end ExplicitBounds2.Abc.NSAddMulSqrt
