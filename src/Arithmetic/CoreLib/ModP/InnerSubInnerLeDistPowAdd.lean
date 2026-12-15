module

public import Arithmetic.CoreLib.ModP.IInfGeZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSDistEq
open MetricCone Convexity
variable {K : Type} [Field K] {M : FinSystem.{0} K}

instance (x y : M.F) : IsFiniteMeasure (jointMapEq x y) := by unfold jointMapEq; infer_instance

theorem memLp_eq_gt_jointMap (x y : M.F) : MemLp (fun t : ℝ => t) 2 (jointMapEq x y) :=
  (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ((RFiltration.memLp_eq_gt_one x y).sub (RFiltration.memLp_eq_gt_joint x y))

theorem integral_pow_jointMap_eq (x y : M.F) : ∫ t, t ^ 2 ∂jointMapEq x y = dist x y ^ 2 := by
  rw [RFiltration.dist_pow_eq_integral_pow, jointMapEq, integral_map (by fun_prop) (by fun_prop)]

theorem jointMap_real_univ_eq (x y : M.F) : (jointMapEq x y).real Set.univ = M.totalOf := by
  rw [jointMapEq, map_measureReal_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, RFiltration.joint_real_univ_eq]
  rfl

theorem integrable_eq_gt_sub_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) (A : ℝ) :
    Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((h.abs.sub (memLp_const A)).sup (memLp_const 0)).integrable_sq

theorem tendsto_eq_gt2 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (A : ℝ) (t : ℝ) => (max (|t| - A) 0) ^ 2) (f := fun _ => 0) (fun t => t ^ 2)
    (.of_forall fun A => by fun_prop) ?_ h.integrable_sq (ae_of_all _ fun t => ?_)
  · simpa using this
  · filter_upwards [eventually_ge_atTop 0] with A hA
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs t]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |t|] with A hA
    rw [max_eq_right (by linarith), zero_pow two_ne_zero]

theorem dist_pow_le_mul_integral_max_abs (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂jointMapEq x y) + 2 * A ^ 2 * M.totalOf := by
  have int := integrable_eq_gt_sub_zero (memLp_eq_gt_jointMap x y) A
  rw [← integral_pow_jointMap_eq, ← jointMap_real_univ_eq x y, mul_comm (2 * A ^ 2), ← smul_eq_mul (Measure.real _ _),
    ← integral_const, ← integral_const_mul, ← integral_add (int.const_mul 2) (integrable_const _)]
  refine integral_mono (memLp_eq_gt_jointMap x y).integrable_sq ((int.const_mul 2).add (integrable_const _)) fun t => ?_
  have h₁ : |t| ≤ max (|t| - A) 0 + A := by linarith [le_max_left (|t| - A) 0]
  have h₂ := pow_le_pow_left₀ (abs_nonneg t) h₁ 2
  rw [sq_abs] at h₂
  dsimp only
  nlinarith [sq_nonneg (max (|t| - A) 0 - A)]

theorem inner__eq_inner__add_inner_ {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] (V x : X) :
    inner_ V (x ⊞₂ V) = inner_ V x + inner_ V V := by
  have h₁ := dist_pow_eq_pow_add V (V ⊞₂ x)
  rw [dist_eq_nrm2, nrm_pow_eq_nrm_pow_add_nrm] at h₁
  rw [eq70, inner__eq_nrm_pow2]
  linarith

theorem iInf_le_dist_smul2 (V x y : M.F) (t : ℝ≥0) : iInfGeZero V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t

theorem iInf_le_dist2 (V x y : M.F) : iInfGeZero V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa only [one_smul] using iInf_le_dist_smul2 V x y 1

theorem iInf_eq_dist2 {V u u' : M.F} (h : inner_ V (u ⊞₂ u') = inner_ V u + inner_ V u') : iInfGeZero V u u' = dist u u' := by
  simp only [iInfGeZero, eq497 V u u' h, ciInf_const]

theorem iInf_eq_dist {V u u' : M.F} (h : inner_ V (u ⊞₂ u') = inner_ V u + inner_ V u') :
    iInfGeZero V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  have shift : ∀ (x : M.F) (t : ℝ≥0), (x ⊞₂ V) ⊞₂ t • V = x ⊞₂ (1 + t) • V := fun x t => by
    rw [← smul_eq_add_smul6, one_smul]
  simp only [iInfGeZero, shift, eq497 V u u' h, ciInf_const]

theorem iInf_eq_dist3 (V x : M.F) : iInfGeZero V x V = dist x V := iInf_eq_dist2 (inner__eq_inner__add_inner_ V x)

theorem jointMap_eq_jointMap_zero (V u : M.F) : jointMapEq (u ⊞₂ V) V = jointMapEq u 0 := by
  simpa only [zero_eq10] using jointMap_eq_jointMap V u 0 (by simp)

theorem inner__sub_inner__le_dist_pow_add (V x u : M.F) :
    inner_ x u - inner_ V u ≤ (dist x V ^ 2 + nrm u ^ 2 - iInfGeZero V x (u ⊞₂ V) ^ 2) / 2 := by
  have h₁ := pow_le_pow_left₀ (zero_le_iInf V x (u ⊞₂ V)) (iInf_le_dist3 V x (u ⊞₂ V)) 2
  rw [dist_pow_eq_pow_add, nrm_pow_eq_nrm_pow_add_nrm] at h₁
  have h₂ := inner__add_inner__inner_ x u V
  rw [dist_pow_eq_pow_add, inner__eq_inner_ V u]
  linarith

theorem dist_pow_eq_mul {V x y z : M.F} (h : inner_ V (x ⊞₂ y) = inner_ V x + inner_ V y) (e : x ⊞₂ y = z ⊞₂ V) :
    dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h₁ := eq497 V z V (inner__eq_inner__add_inner_ V z) 1
  have two : V ⊞₂ V = (2 : ℝ≥0) • V := by
    simpa only [one_smul, one_add_one_eq_two] using smul_eq_add_smul5 1 1 V
  rw [one_smul, ← e, two] at h₁
  rw [← h₁, dist_pow_eq_pow_add, nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, inner__eq_inner_ _ V, h, dist_pow_eq_pow_add, dist_pow_eq_pow_add, dist_pow_eq_pow_add,
    inner__eq_inner_ x V, inner__eq_inner_ y V]
  push_cast
  ring

theorem iInf_le_dist {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : iInfGeZero V z x ≤ dist y V := by
  refine (iInf_le_dist2 V z x).trans ?_
  rw [← e]
  simpa only [dist_self, zero_add] using dist_dist2 x y x V

end CoreLib.ModP.NSDistEq
