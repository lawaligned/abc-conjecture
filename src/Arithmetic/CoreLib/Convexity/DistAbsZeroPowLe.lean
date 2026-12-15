module

public import Arithmetic.CoreLib.Convexity.ProjMem
import Arithmetic.CoreLib.Convexity.SumDistLeSumDist
import Arithmetic.CoreLib.Convexity.AbsZeroAddOneEqGeodPtAbsZeroAdd
import Arithmetic.CoreLib.Convexity.MemIccField

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace Convexity
variable {X : Type*} [MetricSpace X] [Convexity X]

private theorem dist_proj_pow_le {K : Set X} (h : IsClosedConvex K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have four := add_le5 u (proj K u) (proj K y) y
  have angle := (proj_mem_and_mem_dist_proj_pow h y).2 _ (proj_mem h u)
  rw [dist_comm (proj K u) y, dist_comm (proj K u) (proj K y), dist_comm (proj K y) y, dist_comm y u] at four
  linarith

theorem sum_dist_eq_gt (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 := sumDist_le_sumDist x
theorem sum_fin_add_one_imp_dist_absZero {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (absZeroEq7 (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := sum_fin_add_one y n
theorem dist_proj_inter_pow {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : EqMem K) (y : X) (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have mem := h.proj_mem S T _ (proj_mem (h.cc T) y)
  exact (pow_le_pow_left₀ dist_nonneg (dist_proj_le_dist (h.cc _) y mem) 2).trans (dist_proj_pow_le (h.cc S) y _)
theorem memIcc3 {γ : ℝ≥0 → X} {c : ℝ} (h : DistEqMul γ c) : MemIccZeroOneSub (field5 γ) := h.memIcc_field
theorem dist_proj_pow_le_dist_proj_pow {K : Set X} (h : IsClosedConvex K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := dist_proj_pow_le h u y
theorem dist_absZero_le {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (absZeroEq7 x n) (absZeroEq7 y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hα := one_div_add_mem n
    have eq23 := mul_le_mul_of_nonneg_left (ih fun i hi => h i (hi.trans n.le_succ)) (sub_nonneg.2 hα.2)
    have new := mul_le_mul_of_nonneg_left (h _ le_rfl) hα.1
    refine (dist_geodPt_le_one_sub_mul_dist _ _ _ _ hα).trans ?_
    linarith
theorem absZero_mem {K : Set X} (hK : MemIccZeroOneGeodPt K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    absZeroEq7 x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact hK _ (ih fun i hi => h i (hi.trans n.le_succ)) _ (h _ le_rfl) _ (one_div_add_mem n)
theorem absZero_eq_absZero_eq {Y : Type*} [MetricSpace Y] [Convexity Y] {f : X → Y} (hf : Isometry f) (x : ℕ → X) (n : ℕ) :
    f (absZeroEq7 x n) = absZeroEq7 (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [absZero_add_one_eq_geodPt_absZero_add, absZero_add_one_eq_geodPt_absZero_add, geodPt_eq_geodPt hf _ _ (one_div_add_mem n), ih]
theorem dist_absZero_pow_le {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (absZeroEq7 x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤ dist (absZeroEq7 x i) (x (i + 1)) ^ 2) :
    dist (absZeroEq7 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero => simpa [absZeroEq7] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    refine le_div_add_one n (ih (fun i hi => hr i (hi.trans n.le_succ)) fun i hi => h i (hi.trans n.lt_succ_self)) ?_
    refine (dist_geodPt_pow_le (one_div_add_mem n) (h n n.lt_succ_self)).trans ?_
    gcongr
    exact hr _ le_rfl
end Convexity

end CoreLib
