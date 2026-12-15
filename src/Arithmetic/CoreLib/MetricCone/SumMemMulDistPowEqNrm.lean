module

public import Arithmetic.CoreLib.MetricCone.InnerSmulEqInnerAddMulNrm
public import Arithmetic.CoreLib.Convexity.DistAbsZeroPowLe

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib.MetricCone.NSAbsZeroEq
open Convexity

variable {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X]

theorem inner__proj_eq_nrm_proj_pow_and {K : Set X} (h : IsClosedConvex K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    inner_ z (proj K z) = nrm (proj K z) ^ 2 ∧ ∀ u ∈ K, inner_ z u ≤ inner_ (proj K z) u := by
  have key : ∀ u ∈ K, nrm (proj K z) ^ 2 + inner_ z u ≤ inner_ z (proj K z) + inner_ (proj K z) u := fun u hu => by
    have := (proj_mem_and_mem_dist_proj_pow h z).2 u hu
    simp only [dist_pow_eq_pow_add] at this
    linarith
  have h₀ := key _ (hs 0 _ (proj_mem h z))
  have h₂ := key _ (hs 2 _ (proj_mem h z))
  simp only [inner__smul_eq_mul_inner_2, inner__eq_nrm_pow2, NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  exact ⟨by linarith, fun u hu => by linarith [key u hu]⟩

omit [Convexity X] in
theorem sum_mem_mul_dist_pow_eq_nrm {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1) (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      nrm u ^ 2 + ∑ i ∈ s, w i * nrm (x i) ^ 2 - 2 * ∑ i ∈ s, w i * inner_ (x i) u := by
  rw [← one_mul (nrm u ^ 2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [dist_pow_eq_pow_add, inner__eq_inner_]; ring

theorem sum_mem_mul_inner__le_inner__structureEq [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * inner_ (x i) u ≤ inner_ (structureEqMemDecidableEq s w x) u) ∧
      ∑ i ∈ s, w i * inner_ (x i) (structureEqMemDecidableEq s w x) = nrm (structureEqMemDecidableEq s w x) ^ 2 := by
  have key : ∀ u, nrm (structureEqMemDecidableEq s w x) ^ 2 + ∑ i ∈ s, w i * inner_ (x i) u ≤
      ∑ i ∈ s, w i * inner_ (x i) (structureEqMemDecidableEq s w x) + inner_ (structureEqMemDecidableEq s w x) u := fun u => by
    have := dist_structureEq_pow_add_sum_mem_mul s w x h0 h1 u
    rw [sum_mem_mul_dist_pow_eq_nrm s w x h1, sum_mem_mul_dist_pow_eq_nrm s w x h1, dist_pow_eq_pow_add, inner__eq_inner_ u] at this
    linarith
  have hsum : ∀ a : ℝ≥0, ∑ i ∈ s, w i * inner_ (x i) (a • structureEqMemDecidableEq s w x) = a * ∑ i ∈ s, w i * inner_ (x i) (structureEqMemDecidableEq s w x) :=
    fun a => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [inner__smul_eq_mul_inner_2]; ring
  have h₀ := key ((0 : ℝ≥0) • structureEqMemDecidableEq s w x)
  have h₂ := key ((2 : ℝ≥0) • structureEqMemDecidableEq s w x)
  rw [hsum, inner__smul_eq_mul_inner_2, inner__eq_nrm_pow2] at h₀ h₂
  rw [NNReal.coe_zero] at h₀
  rw [NNReal.coe_ofNat] at h₂
  exact ⟨fun u => by linarith [key u], by linarith⟩

theorem eq_smul_eq (x n : X) : field5 (fun t : ℝ≥0 => t • x) n = inner_ x n := by
  refine Tendsto.limUnder_eq ?_
  have h₁ : Tendsto (fun t : ℝ≥0 => inner_ x n - nrm n ^ 2 / 2 / (t : ℝ)) atTop (𝓝 (inner_ x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [sub_zero] at h₁
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht.ne'
  simp only [dist_pow_eq_pow_add, zero_smul', nrm_zero_eq_zero, inner__zero_eq_zero4, inner__smul_eq_mul_inner_2, inner__eq_inner_ n x]
  field_simp
  ring

end CoreLib.MetricCone.NSAbsZeroEq
