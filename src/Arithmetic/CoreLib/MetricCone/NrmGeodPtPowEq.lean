module

public import Arithmetic.CoreLib.MetricCone.Basic
public import Arithmetic.CoreLib.Convexity.GeodPtEqGeodPt

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib.MetricCone.NSAbsZeroEq
open Convexity

section Metric
variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem smul_zero_eq_zero (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]

theorem zero_le_nrm (x : X) : 0 ≤ nrm x := dist_nonneg

theorem nrm_zero_eq_zero : nrm (0 : X) = 0 := dist_self _

theorem nrm_smul_eq_mul_nrm (a : ℝ≥0) (x : X) : nrm (a • x) = a * nrm x := by
  rw [nrm, nrm, ← distSmulEq, smul_zero_eq_zero]

theorem inner__eq_inner_ (x y : X) : inner_ x y = inner_ y x := by rw [inner_, inner_, dist_comm, add_comm]

theorem inner__eq_nrm_pow2 (x : X) : inner_ x x = nrm x ^ 2 := by simp [inner_]

theorem inner__zero_eq_zero3 (x : X) : inner_ x 0 = 0 := by simp [inner_, nrm]

theorem inner__zero_eq_zero4 (x : X) : inner_ 0 x = 0 := by rw [inner__eq_inner_, inner__zero_eq_zero3]

theorem dist_pow_eq_pow_add (x y : X) : dist x y ^ 2 = nrm x ^ 2 + nrm y ^ 2 - 2 * inner_ x y := by rw [inner_]; ring

theorem eq201 {x y : X} (h : nrm x ^ 2 + nrm y ^ 2 ≤ 2 * inner_ x y) : x = y := by
  have h₁ : dist x y ^ 2 ≤ 0 := by rw [dist_pow_eq_pow_add]; linarith
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))

theorem continuous_ge_zero_eq_gt_one_smul : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 :=
    fun q => by
      rw [← distSmulEq, ← geZeroDist]
      exact dist_triangle _ _ _
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have hc : Continuous fun q : ℝ≥0 × X => q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 := by fun_prop
  simpa using hc.tendsto p

theorem inner__smul_eq_pow (a : ℝ≥0) (x y : X) : inner_ (a • x) (a • y) = a ^ 2 * inner_ x y := by
  rw [inner_, inner_, nrm_smul_eq_mul_nrm, nrm_smul_eq_mul_nrm, distSmulEq]; ring

end Metric

variable {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X]

theorem smul_geodPt_eq_geodPt_smul (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • geodPt x y t = geodPt (a • x) (a • y) t := by
  refine eq_geodPt2 ht (le_of_eq ?_) (le_of_eq ?_)
  · rw [distSmulEq, distSmulEq, dist_geodPt_eq_mul_dist x y ht]; ring
  · rw [distSmulEq, distSmulEq, dist_geodPt_eq_one_sub_mul_dist x y ht]; ring

theorem geodPt_smul_eq_smul (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : (c : ℝ) = (1 - t) * a + t * b) :
    geodPt (a • x) (b • x) t = c • x := by
  refine (eq_geodPt2 ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have : (a : ℝ) - c = t * (a - b) := by rw [hc]; ring
    rw [geZeroDist, geZeroDist, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have : (c : ℝ) - b = (1 - t) * (a - b) := by rw [hc]; ring
    rw [geZeroDist, geZeroDist, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

theorem geodPt_zero_eq_smul (x : X) {t : ℝ≥0} (ht : t ≤ 1) : geodPt 0 x t = t • x := by
  have := geodPt_smul_eq_smul x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this

theorem mul_inner__le_inner_ {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * inner_ x y ≤ inner_ (a • x) y := by
  have h := dist_geodPt_pow_le_one_sub_mul 0 x y (t := a) ⟨a.2, ha⟩
  rw [geodPt_zero_eq_smul x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [inner_, inner_, nrm_smul_eq_mul_nrm]
  simp only [nrm]
  linarith

theorem inner__smul_eq_mul {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : inner_ (a • x) y = a * inner_ x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', inner__zero_eq_zero4]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (mul_inner__le_inner_ ha x y)
  have h := mul_inner__le_inner_ ha y (a • x)
  rw [inner__smul_eq_pow, inner__eq_inner_ y, inner__eq_inner_ y] at h
  linarith

theorem inner__smul_eq_mul_inner_ (a : ℝ≥0) (x y : X) : inner_ (a • x) y = a * inner_ x y := by
  rcases le_total a 1 with ha | ha
  · exact inner__smul_eq_mul ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := inner__smul_eq_mul (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

theorem inner__smul_eq_mul_inner_2 (a : ℝ≥0) (x y : X) : inner_ x (a • y) = a * inner_ x y := by
  rw [inner__eq_inner_, inner__smul_eq_mul_inner_, inner__eq_inner_]

theorem inner__smul_eq_inner_ (a b : ℝ≥0) (x y : X) : inner_ (a • x) (b • y) = a * b * inner_ x y := by
  rw [inner__smul_eq_mul_inner_, inner__smul_eq_mul_inner_2, mul_assoc]

theorem le_zero8 {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h0 : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C := h ⟨(C + 1) / d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith

theorem memIcc_inner_ (z : X) : MemIccZeroOneSub (inner_ z) := fun x y t ht => by
  refine sub_nonpos.1 (le_zero8 (C := ((1 - t) * nrm x ^ 2 + t * nrm y ^ 2 - t * (1 - t) * dist x y ^ 2
    - nrm (geodPt x y t) ^ 2) / 2) fun T => ?_)
  have h := dist_geodPt_pow_le_one_sub_mul x y (T • z) ht
  simp only [dist_pow_eq_pow_add (T • z), inner__smul_eq_mul_inner_] at h
  linarith

theorem nrm_geodPt_pow_eq (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    nrm (geodPt x y t) ^ 2 = (1 - t) ^ 2 * nrm x ^ 2 + t ^ 2 * nrm y ^ 2 + 2 * t * (1 - t) * inner_ x y := by
  have hxy := dist_pow_eq_pow_add x y
  apply le_antisymm
  · have h := dist_geodPt_pow_le_one_sub_mul x y 0 ht
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    simp only [nrm] at h ⊢
    linarith
  · have h₁ := memIcc_inner_ x x y t ht
    have h₂ := dist_pow_eq_pow_add x (geodPt x y t)
    rw [dist_geodPt_eq_mul_dist x y ht, mul_pow, hxy] at h₂
    rw [inner__eq_nrm_pow2] at h₁
    linarith

end CoreLib.MetricCone.NSAbsZeroEq
