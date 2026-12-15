module

public import Arithmetic.CoreLib.ModP.ExistsImpIsometry
import Arithmetic.CoreLib.MetricCone.Lemmas

@[expose] public section

open Filter Topology
open scoped NNReal
namespace CoreLib.ModP.NSStruct9
open MetricCone Convexity
variable {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] {n n' : X} {x : ℕ → X}

theorem struct_absZero (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, Struct39 n n' (x i)) : Struct39 n n' (absZeroEq14 x k) := by
  induction k with
  | zero => exact struct_zero3 n n'
  | succ k ih => exact Struct39.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem inner__absZero_eq_zero (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, Struct39 n n' (x i)) (h0 : ∀ i < k, inner_ n (x i) = 0) :
    inner_ n (absZeroEq14 x k) = 0 := by
  induction k with
  | zero => exact inner__zero_eq_zero3 n
  | succ k ih =>
    rw [absZeroEq14, Struct39.inner__eq_inner__add_inner_2 o (struct_absZero o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) fun i hi => h0 i (by omega), h0 k (by omega), add_zero]

theorem nrm_absZero_pow_eq {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, nrm (x i) = r)
    (h : ∀ i k, i < k → Struct39 (x k) (x' k) (x i) ∧ inner_ (x k) (x i) = 0) (k : ℕ) : nrm (absZeroEq14 x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [absZeroEq14]
  | succ k ih =>
    rw [absZeroEq14, nrm_pow_eq_nrm_pow_add_nrm, ih, hr, inner__eq_inner_,
      inner__absZero_eq_zero (o k) (fun i hi => (h i k hi).1) fun i hi => (h i k hi).2]
    push_cast
    ring

theorem absZero_eq_gt_eq (o : n ⊞₂ n' = 0) (h : ∀ i, Struct39 n n' (x i)) (k : ℕ) :
    absZeroEq14 (fun i => x i ⊞₂ n) k = absZeroEq14 x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [absZeroEq14]
  | succ k ih =>
    have aux25 := struct_absZero o fun i (_ : i < k) => h i
    rw [absZeroEq14, absZeroEq14, ih, Struct39.eq368 (smul_zero2 o k) o (aux25.smul8 k) ((h k).smul8 k) aux25 (h k)
      ((struct50 o).smul k), Nat.cast_succ, ← smul_eq_add_smul5, one_smul]

theorem absZero_eq_gt_smul (c : ℝ≥0) (x : ℕ → X) (k : ℕ) : absZeroEq7 (fun i => c • x i) k = c • absZeroEq7 x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [absZeroEq7, absZeroEq7, ih, MetricCone.smul_geodPt_eq_geodPt_smul _ _ _ ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩]

theorem tendsto_absZero_eq_gt (o : n ⊞₂ n' = 0) (h : ∀ i, Struct39 n n' (x i)) {C : ℝ}
    (hC : ∀ k, nrm (absZeroEq14 x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (absZeroEq7 fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have mean : ∀ k, absZeroEq7 (fun i => x i ⊞₂ n) k = n ⊞₂ absZeroEq7 x k := fun k => by
    rw [absZero_eq_ge_zero_add_one_inv, absZero_eq_ge_zero_add_one_inv, ← absZero_eq_aux, ← absZero_eq_aux, absZero_eq_gt_eq o h, smul_eq_smul, eq70, smul_smul,
      Nat.cast_succ, inv_mul_cancel₀ (by positivity), one_smul]
  have mulSubOne2 : ∀ k, nrm (absZeroEq7 x k) = √(C * (1 / (k + 1))) := fun k => by
    have := hC (k + 1)
    rw [absZero_add_one_eq, nrm_smul_eq_mul_nrm] at this
    push_cast at this
    refine ((Real.sqrt_eq_iff_eq_sq ?_ (zero_le_nrm _)).2 ?_).symm
    · have : 0 ≤ C := by simpa using (sq_nonneg _).trans_eq (hC 1)
      positivity
    · field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have lim : Tendsto (absZeroEq7 fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [mean, dist_comm _ n, dist_eq_nrm2, mulSubOne2]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  simp only [funext (absZero_eq_gt_smul c _)]
  exact (MetricCone.continuous_ge_zero_eq_gt_one_smul.tendsto (c, n)).comp (tendsto_const_nhds.prodMk_nhds lim)

end CoreLib.ModP.NSStruct9
