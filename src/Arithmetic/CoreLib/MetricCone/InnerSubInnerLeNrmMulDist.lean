module

public import Arithmetic.CoreLib.MetricCone.Basic
public import Arithmetic.CoreLib.Convexity.DistAbsZeroPowLe
import Arithmetic.CoreLib.MetricCone.SumMemMulDistPowEqNrm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X]
section Metric
omit [Convexity X]
theorem dist_smul_eq_mul_dist (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y := distSmulEq a x y
@[simp] theorem zero_ge_zero_smul (x : X) : (0 : ℝ≥0) • x = 0 := zero_smul' x
@[simp] theorem smul_zero_eq_zero (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_ge_zero_smul (0 : X), ← mul_smul, mul_zero]
theorem zero_le_nrm (x : X) : 0 ≤ nrm x := dist_nonneg
@[simp] theorem nrm_zero_eq_zero : nrm (0 : X) = 0 := dist_self _
theorem nrm_eq_zero_iff {x : X} : nrm x = 0 ↔ x = 0 := dist_eq_zero
theorem nrm_smul_eq_mul_nrm (a : ℝ≥0) (x : X) : nrm (a • x) = a * nrm x := by
  rw [nrm, nrm, ← dist_smul_eq_mul_dist, smul_zero_eq_zero]
theorem inner__eq_inner_ (x y : X) : inner_ x y = inner_ y x := by rw [inner_, inner_, dist_comm, add_comm]
theorem inner__eq_nrm_pow2 (x : X) : inner_ x x = nrm x ^ 2 := by simp [inner_]
@[simp] theorem inner__zero_eq_zero3 (x : X) : inner_ x 0 = 0 := by simp [inner_, nrm]
@[simp] theorem inner__zero_eq_zero4 (x : X) : inner_ 0 x = 0 := by rw [inner__eq_inner_, inner__zero_eq_zero3]
theorem dist_pow_eq_pow_add (x y : X) : dist x y ^ 2 = nrm x ^ 2 + nrm y ^ 2 - 2 * inner_ x y := by rw [inner_]; ring
theorem abs_inner__abs_le_nrm_mul_nrm (x y : X) : |inner_ x y| ≤ nrm x * nrm y := by
  have h₁ : dist x y ≤ nrm x + nrm y := dist_triangle_right x y 0
  have h₂ : |nrm x - nrm y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), zero_le_nrm x, zero_le_nrm y]) h₁
  have h₄ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), abs_nonneg (nrm x - nrm y)]) h₂
  rw [sq_abs] at h₄
  rw [inner_, abs_le]
  constructor <;> nlinarith
theorem continuous_eq_gt_inner__one : Continuous fun p : X × X => inner_ p.1 p.2 := by unfold inner_ nrm; fun_prop
theorem continuous_ge_zero_eq_gt_one_smul : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := NSAbsZeroEq.continuous_ge_zero_eq_gt_one_smul
theorem inner__eq_inner_7 {Y : Type*} [MetricSpace Y] [MetricCone Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0) (x y : X) :
    inner_ (f x) (f y) = inner_ x y := by simp only [inner_, nrm, ← h0, hf.dist_eq]
end Metric
theorem inner__smul_eq_inner_ (a b : ℝ≥0) (x y : X) : inner_ (a • x) (b • y) = a * b * inner_ x y := NSAbsZeroEq.inner__smul_eq_inner_ a b x y
theorem inner__add_inner__inner_ (z x y : X) : inner_ z x + inner_ z y ≤ inner_ z (x ⊞₂ y) := NSAbsZeroEq.inner__add_inner__inner_ z x y
theorem nrm_pow_eq_nrm_pow_add_nrm (x y : X) : nrm (x ⊞₂ y) ^ 2 = nrm x ^ 2 + nrm y ^ 2 + 2 * inner_ x y := NSAbsZeroEq.nrm_pow_eq_nrm_pow_add_nrm x y
theorem dist_dist2 (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := NSAbsZeroEq.dist_dist2 x y x' y'
theorem dist_eq_nrm2 (x y : X) : dist x (x ⊞₂ y) = nrm y := NSAbsZeroEq.dist_eq_nrm2 x y
theorem inner__sub_inner__sub_inner__add_inner_ (x x' y y' : X) : inner_ x y - inner_ x' y - inner_ x y' + inner_ x' y' ≤ dist x x' * dist y y' := NSAbsZeroEq.inner__sub_inner__sub_inner__add_inner_ x x' y y'
theorem ZeroMemSmulGeZero.eq520 {K : Set X} (h : ZeroMemSmulGeZero K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := NSAbsZeroEq.eq374 h hx hy hz
theorem eq70 (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, Convexity.mid_eq_mid]
@[simp] theorem zero_eq (x : X) : x ⊞₂ 0 = x := NSAbsZeroEq.zero_eq x
@[simp] theorem zero_eq10 (x : X) : 0 ⊞₂ x = x := by rw [eq70, zero_eq]
theorem smul_eq_smul (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := NSAbsZeroEq.smul_eq_smul a x y
theorem smul_eq_add_smul5 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := NSAbsZeroEq.smul_eq_add_smul5 a b x
theorem smul_geodPt_eq_geodPt_smul (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • Convexity.geodPt x y t = Convexity.geodPt (a • x) (a • y) t := NSAbsZeroEq.smul_geodPt_eq_geodPt_smul a x y ht
theorem geodPt_eq_one_sub_toNNReal_smul_toNNReal (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Convexity.geodPt x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := NSAbsZeroEq.geodPt_eq_one_sub_toNNReal_smul_toNNReal x y ht
theorem mid_eq_one_div (x y : X) : Convexity.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  rw [box, ← mul_smul]; norm_num
theorem inner__sub_inner__le_nrm_mul_dist (x y y' : X) : inner_ x y - inner_ x y' ≤ nrm x * dist y y' := by
  have := inner__sub_inner__sub_inner__add_inner_ x 0 y y'
  rwa [inner__zero_eq_zero4, inner__zero_eq_zero4, sub_zero, add_zero] at this
theorem abs_inner__sub_inner_ (x y y' : X) : |inner_ x y - inner_ x y'| ≤ nrm x * dist y y' :=
  abs_sub_le_iff.2 ⟨inner__sub_inner__le_nrm_mul_dist x y y', dist_comm y y' ▸ inner__sub_inner__le_nrm_mul_dist x y' y⟩
theorem inner__smul_eq_mul_inner_ (a : ℝ≥0) (x y : X) : inner_ (a • x) y = a * inner_ x y := by
  simpa using inner__smul_eq_inner_ a 1 x y
theorem inner__smul_eq_mul_inner_2 (a : ℝ≥0) (x y : X) : inner_ x (a • y) = a * inner_ x y := by
  simpa using inner__smul_eq_inner_ 1 a x y
theorem memIcc_inner_ (z : X) : Convexity.MemIccZeroOneSub (inner_ z) := NSAbsZeroEq.memIcc_inner_ z
theorem continuous_eq_gt_one : Continuous fun p : X × X => p.1 ⊞₂ p.2 := NSAbsZeroEq.continuous_eq_gt_one
theorem eq298 {w x y : X} (h : nrm w ≤ nrm (x ⊞₂ y)) (h' : nrm (x ⊞₂ y) ^ 2 ≤ inner_ w x + inner_ w y) :
    w = x ⊞₂ y := NSAbsZeroEq.eq298 h h'
theorem eq312 {Y : Type*} [MetricSpace Y] [MetricCone Y] [Convexity Y] {f : X → Y} (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  rw [box, hs, Convexity.mid, Convexity.geodPt_eq_geodPt2 hf h (by norm_num)]; rfl
theorem memIcc2 {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) :
    Convexity.MemIccZeroOneGeodPt K := fun x hx y hy t ht => by
  rw [geodPt_eq_one_sub_toNNReal_smul_toNNReal x y ht]; exact hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem mem47 {K : Set X} (h : Convexity.MemIccZeroOneGeodPt K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K := hs _ _ (h x hx y hy _ (by norm_num))
theorem inner__proj_eq_nrm_proj_pow_and {K : Set X} (h : Convexity.IsClosedConvex K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    inner_ z (Convexity.proj K z) = nrm (Convexity.proj K z) ^ 2 ∧ ∀ u ∈ K, inner_ z u ≤ inner_ (Convexity.proj K z) u :=
  NSAbsZeroEq.inner__proj_eq_nrm_proj_pow_and h hs z
theorem sum_mem_mul_inner__le_inner__structureEq [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * inner_ (x i) u ≤ inner_ (Convexity.structureEqMemDecidableEq s w x) u) ∧
      ∑ i ∈ s, w i * inner_ (x i) (Convexity.structureEqMemDecidableEq s w x) = nrm (Convexity.structureEqMemDecidableEq s w x) ^ 2 := NSAbsZeroEq.sum_mem_mul_inner__le_inner__structureEq s w x h0 h1
theorem absZero_eq_ge_zero_add_one_inv (x : ℕ → X) (n : ℕ) : Convexity.absZeroEq7 x n = ((n : ℝ≥0) + 1)⁻¹ • aux14 x (n + 1) :=
  NSAbsZeroEq.absZero_eq_ge_zero_add_one_inv x n
theorem sum_mem_range_inner__le_inner__aux (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, inner_ z (x i) ≤ inner_ z (aux14 x n) :=
  NSAbsZeroEq.sum_mem_range_inner__le_inner__aux z x n
theorem antitone_ge_zero_eq_gt_dist_smul (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  NSAbsZeroEq.antitone_ge_zero_eq_gt_dist_smul V x y
theorem distEq_ge_zero_eq_gt_smul_nrm (x : X) : Convexity.DistEqMul (fun t : ℝ≥0 => t • x) (nrm x) := fun s t => by
  rw [geZeroDist, mul_comm]; rfl
theorem eq_smul_eq (x n : X) : Convexity.field5 (fun t : ℝ≥0 => t • x) n = inner_ x n := NSAbsZeroEq.eq_smul_eq x n
end MetricCone

end CoreLib
