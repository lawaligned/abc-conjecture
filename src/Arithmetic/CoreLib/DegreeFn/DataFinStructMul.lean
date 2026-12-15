module

public import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
import Arithmetic.CoreLib.NSFinMulTheorem.DistPushforwardEqOneNamespaceOne

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace GlobalSystem
variable {A : GlobalSystem} {k : ℕ}
theorem struct40 (E : ProjLine.Data2 A.M k) (h : ∀ v, A.RangeStepFinite (E.z v)) (e : ℕ) : A.Struct70 (E.fn138 e) :=
  (E.struct_fin_add_and (fun v => (h v).2) e e).2
theorem rangeStep_mass (E : ProjLine.Data2 A.M k) (h : ∀ v, A.RangeStepFinite (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.RangeStepFinite ((E.h A.mass).eq20 p) := by
  refine ⟨(E.range_eq_gt_theoremPred.image (·.eq20 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [E.step_eq_theoremPred, E.theoremPred_eq_add_map _ hp]
  exact struct_map_sub _ (E.struct_fin_add_and (fun v => (h v).2) _ _).1
theorem rangeStep2 (E : ProjLine.Data2 A.M k) (h : ∀ v, A.RangeStepFinite (E.z v)) (p : ℚ × ℚ) : A.RangeStepFinite (E.eq20 p) := by
  by_cases hp : E.Pred49 p
  · exact E.eq502 hp ▸ rangeStep_mass E h hp.1
  · rw [ProjLine.Data2.eq20, dite_eq_right hp]
    exact RangeStepFinite.trivObj
theorem Data2FinImpMatrixFin.eqCast (E : Data2FinImpMatrixFin A k) (P : Nat.Primes)
    (h : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.field40 v 0 0 * E.field40 w 0 1 - E.field40 v 0 1 * E.field40 w 0 0) :
    ∃ E', E.EqCastMatAnd P E' := by
  refine ⟨⟨fun v => castMat _ (E.field40 v), fun v => ?_, fun v w hvw e => h hvw ?_, fun v => A.pushforwardEqRes P (E.z v), E.R,
    fun v => integralIn_pushforwardEq P (E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [← Int.cast_det, E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (AlgebraicClosureZModOne P)]
    push_cast
    exact sub_eq_zero.2 e
theorem red_le (E : Data2FinImpMatrixFin A k) (P : Nat.Primes) (E' : ProjLine.Data2 (A.res P).M k) (h : E.EqCastMatAnd P E') (e : ℕ) :
    A.red P (E.fn138 e) ≤ E'.fn138 e := NSFinMulTheorem.red_le E h e
end GlobalSystem

namespace DegreeFn
open GlobalSystem
variable {A : GlobalSystem} (d : DegreeFn A) (C : ℝ)

def DataFinStructMul : Prop := ∀ {k} (E : Data2FinImpMatrixFin A k) (ν : Struct24 A) (e : ℕ), 2 * E.eq_add ≤ e →
  ∑ v, -d.subSumMem ν (E.z v) - C * e ^ 2 * Real.log (2 * E.H * e) ≤ d.degAddSum ν (E.fn138 e)
def DataFinLeMul : Prop := ∀ {k} (E : Data2FinImpMatrixFin A k) (e : ℕ), e ≤ 2 * E.eq_add + 1 → 1 ≤ E.eq_add →
  ∑ v, -d.D (E.z v) - C * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add) ≤ d.deg (E.fn138 e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add)) ∧
    ∀ P (E' : ProjLine.Data2 (A.res P).M k), E.EqCastMatAnd P E' → FinSystem.dimOf (E'.fn138 e) - FinSystem.dimOf (E.fn138 e) ≤ δ P

private theorem mul_pow_mul_log_mul_le_mul {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem dataFin8 : ∀ᶠ C in atTop, d.DataFinStructMul C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [NSFinMulTheorem.sum_sub_subSum_sub E d ν he, mul_pow_mul_log_mul_le_mul hC E.H e]

private theorem sum_mem_relIncl_subSum_mul_log_le {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : Data2FinImpMatrixFin A k) (hR : 1 ≤ E.eq_add) {e : ℕ}
    (he : e ≤ 2 * E.eq_add + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.relInclOfMapCastMatInclOf P (NSFinMulTheorem.subSumFieldTheorem E e) (NSFinMulTheorem.fn245 E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add) := by
  have law := NSFinMulTheorem.sum_sub_add_sum E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (struct40 E.toData2 E.fin e), mul_pow_mul_log_mul_le_mul hC E.H E.eq_add]

theorem dataFin12 : ∀ᶠ C in atTop, d.DataFinLeMul C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.relInclOfMapCastMatInclOf P (NSFinMulTheorem.subSumFieldTheorem E e) (NSFinMulTheorem.fn245 E e), fun _ => ENNReal.toReal_nonneg,
    d.sum_mem_relIncl_subSum_mul_log_le hC E hR he, fun P E' h => NSFinMulTheorem.dimOf_sub_dimOf_le_relIncl_subSum E d h e⟩
  have law := NSFinMulTheorem.sum_sub_add_sum E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [mul_pow_mul_log_mul_le_mul hC E.H E.eq_add]

theorem dataFin10 : ∀ᶠ C in atTop, d.DataFinExistsPrimes C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨NSFinMulTheorem.fn198 E, NSFinMulTheorem.zero_le44 E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => NSFinMulTheorem.nrm_pow_eq_nrm_pow_add_mul E h hp hp', fun p hp => NSFinMulTheorem.dist_pushforwardEq_oneNamespace_one E h hp⟩⟩
  have h6 := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (NSFinMulTheorem.le_mul17 E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at h6
  rw [Finset.sum_comm] at h6
  refine h6.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => d.sum_mem_relIncl_subSum_mul_log_le hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end DegreeFn
end CoreLib
