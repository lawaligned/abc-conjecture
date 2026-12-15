module

public import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
public import Arithmetic.CoreLib.HasSumPrimesEqGt
import Arithmetic.CoreLib.RFiltration.AverageEqZero

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib
open MetricCone Convexity

namespace Place2
variable {𝔏 : Type} [ValLattice 𝔏] (v : Place2 𝔏)

theorem zero_eq_zero5 (n : v.T.toSubUnitFintype.X) : v.b 0 n = 0 := by
  simpa using v.smulEq 0 0 0 n

theorem dist_le_dist2 (y y' : RFiltration 𝔏) : dist (v.eq55 y) (v.eq55 y') ≤ dist y y' :=
  (v.of_dist_le y y').1.trans (RFiltration.dist_average_le_dist_average v.totalOf_eq_one y y')

theorem sub_le_dist_mul (y y' z z' : RFiltration 𝔏) :
    v.b y (v.eq55 z) - v.b y' (v.eq55 z') ≤ dist y y' * nrm z + nrm y' * dist z z' := by
  have fn269 : ∀ w, v.fn269 (v.eq55 w) = 0 := fun w => (v.of_dist_le w w).2.1
  have h₁ := (v.of_dist_le y y').2.2.2.2 (v.eq55 z) PosPath.o (fn269 z) v.eq_zero109
  have h₂ := (v.of_dist_le y' 0).2.2.2.2 (v.eq55 z) (v.eq55 z') (fn269 z) (fn269 z')
  rw [v.eq_zero91, v.eq_zero91, v.dist_eq_nrm_average] at h₁
  rw [v.zero_eq_zero5, v.zero_eq_zero5] at h₂
  have e₁ : dist y.average2 y'.average2 * nrm z.average2 ≤ dist y y' * nrm z :=
    mul_le_mul (RFiltration.dist_average_le_dist_average v.totalOf_eq_one y y') (RFiltration.nrm_average_le v.totalOf_eq_one z) (zero_le_nrm _) dist_nonneg
  have e₂ : dist y'.average2 (0 : RFiltration 𝔏).average2 * dist (v.eq55 z) (v.eq55 z') ≤ nrm y' * dist z z' :=
    mul_le_mul (RFiltration.dist_average_le_dist_average v.totalOf_eq_one y' 0) (v.dist_le_dist2 z z') dist_nonneg (zero_le_nrm _)
  linarith [le_of_abs_le h₁, le_of_abs_le h₂]
end Place2

namespace GlobalSystem
variable {A : GlobalSystem}

theorem logMul_eq_zero {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.logMulPadicValInt ℓ u y z = 0 := by
  rw [logMulPadicValInt, h, Nat.cast_zero, ((A.pl ℓ).of_dist_le z z).2.2.2.1, Place2.eq_zero91, mul_zero]

theorem hasSum_eq_gt_logMul (u : ℤ) (y z : A.M.F) : HasSum (fun ℓ => A.logMulPadicValInt ℓ u y z) (A.mul2 u y z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have zero : ∀ ℓ, A.logMulPadicValInt ℓ 0 y z = 0 := fun ℓ => logMul_eq_zero (padicValInt.zero) y z
    simpa only [mul2, zero, finsum_zero] using hasSum_zero
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  rw [mul_eq_sum_mem_logMul hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ =>
    logMul_eq_zero (padicValInt.eq_zero_of_not_dvd fun h => hℓ (fin.mem_toFinset.2 h)) y z

theorem mul_sub_mul_le (u : ℤ) (y y' z z' : A.M.F) :
    A.mul2 u y z - A.mul2 u y' z' ≤ Real.log |(u : ℝ)| * (dist y y' * nrm z + nrm y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((hasSum_eq_gt_logMul u y z).sub (hasSum_eq_gt_logMul u y' z'))
    ((hasSum_primes_eq_gt u).mul_right _)
  have h := (A.pl ℓ).sub_le_dist_mul y y' ((padicValInt ℓ u : ℝ≥0) • z) ((padicValInt ℓ u : ℝ≥0) • z')
  rw [nrm_smul_eq_mul_nrm, MetricCone.dist_smul_eq_mul_dist, NNReal.coe_natCast] at h
  rw [logMulPadicValInt, logMulPadicValInt, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)

theorem mul_zero_eq_zero (u : ℤ) (z : A.M.F) : A.mul2 u 0 z = 0 := by
  simp only [mul2, logMulPadicValInt, Place2.zero_eq_zero5, mul_zero, finsum_zero]

theorem abs_mul_abs_le (u : ℤ) (y z : A.M.F) : |A.mul2 u y z| ≤ Real.log |(u : ℝ)| * (nrm y * nrm z) := by
  have h₁ := mul_sub_mul_le u y 0 z z
  have h₂ := mul_sub_mul_le u 0 y z z
  rw [mul_zero_eq_zero, dist_self, mul_zero, add_zero] at h₁ h₂
  rw [dist_comm] at h₂
  exact abs_le.2 ⟨by rw [nrm]; linarith, by rw [nrm]; linarith⟩

theorem aux264 {v' u : ℤ} (fn94 : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.mul2 (v' * u ^ r) y z - A.mul2 u y w| ≤
      Real.log |(v' : ℝ)| * (nrm y * nrm z) + Real.log |(u : ℝ)| * (nrm y * dist w ((r : ℝ≥0) • z)) := by
  have one : ∀ ℓ : Nat.Primes, |A.logMulPadicValInt ℓ (v' * u ^ r) y z - A.logMulPadicValInt ℓ u y w| ≤
      Real.log ℓ * padicValInt ℓ v' * (nrm y * nrm z) +
        Real.log ℓ * padicValInt ℓ u * (nrm y * dist w ((r : ℝ≥0) • z)) := fun ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    have val : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + padicValInt ℓ u * r := by
      rw [padicValInt.mul fn94 (pow_ne_zero r hu), padicValInt, padicValInt, padicValInt, Int.natAbs_pow,
        padicValNat.pow, mul_comm]
    rw [logMulPadicValInt, logMulPadicValInt, val]
    generalize padicValInt ℓ v' = α
    generalize padicValInt ℓ u = β
    have imp2 : dist (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w) ≤ α * nrm z + β * dist w ((r : ℝ≥0) • z) := by
      refine (dist_triangle _ ((β : ℝ≥0) • (r : ℝ≥0) • z) _).trans (le_of_eq ?_)
      rw [MetricCone.dist_smul_eq_mul_dist, ← mul_smul, geZeroDist, dist_comm _ w, nrm]
      push_cast
      rw [add_sub_cancel_right, Nat.abs_cast]
    have h₁ := (A.pl ℓ).sub_le_dist_mul y y (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w)
    have h₂ := (A.pl ℓ).sub_le_dist_mul y y ((β : ℝ≥0) • w) (((α + β * r : ℕ) : ℝ≥0) • z)
    rw [dist_self, zero_mul, zero_add] at h₁ h₂
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left imp2 (zero_le_nrm y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (Real.log_natCast_nonneg _)
  have diff := (hasSum_eq_gt_logMul (v' * u ^ r) y z).sub (hasSum_eq_gt_logMul u y w)
  have bound := ((hasSum_primes_eq_gt v').mul_right (nrm y * nrm z)).add
    ((hasSum_primes_eq_gt u).mul_right (nrm y * dist w ((r : ℝ≥0) • z)))
  exact abs_le.2 ⟨hasSum_le (fun ℓ => neg_le_of_abs_le (one ℓ)) bound.neg diff,
    hasSum_le (fun ℓ => le_of_abs_le (one ℓ)) diff bound⟩
end GlobalSystem

end CoreLib
