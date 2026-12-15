module

public import Arithmetic.CoreLib.RFiltration.CompStepEqStep
public import Arithmetic.CoreLib.RFiltration.DenseRFiltrationAbsRange

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration.NSAuxAverageEq
variable {L : Type*} [ValLattice L]

theorem struct8 : Struct34 id := ⟨monotone_id, 1, fun a => by simp⟩

theorem struct_eq_gt_max_sub_min (A : ℝ≥0) : Struct34 fun a => max (-A) (min A a) := by
  refine ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => ?_⟩
  have hA : (0 : ℝ) ≤ A := A.2
  have bound : |max (-(A : ℝ)) (min A a)| ≤ A :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  nlinarith [abs_nonneg a]

theorem lipschitzWith_one_eq_gt (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min _).const_max _

theorem sub_max_sub_min (A : ℝ≥0) (a : ℝ) : (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have hA : (0 : ℝ) ≤ A := A.2
  rcases le_total a (-A) with h₁ | h₁
  · rw [min_eq_right (by linarith), max_eq_left h₁, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  rcases le_total a A with h₂ | h₂
  · rw [min_eq_right h₂, max_eq_right h₁, max_eq_right (sub_nonpos.2 (abs_le.2 ⟨h₁, h₂⟩)), sub_self]
  · rw [min_eq_left h₂, max_eq_right (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith)]

theorem sub_add_mul_sub {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h₁ := (le_div_iff₀' hδ).1 (Int.floor_le ((a - θ) / δ))
  have h₂ := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem struct_eq_gt_add_mul_sub_div {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : Struct34 fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have : ⌊(a - θ) / δ⌋ ≤ ⌊(b - θ) / δ⌋ := Int.floor_mono (by gcongr)
    gcongr
  · obtain ⟨h₁, h₂⟩ := sub_add_mul_sub hδ θ a
    have h₃ := mul_nonneg hδ.le (abs_nonneg a)
    exact abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩

theorem dist_comp_pow_eq_integral_sub_pow (φ ψ : ℝ → ℝ) (hφ : Struct34 φ) (hψ : Struct34 ψ) (x : RFiltration L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.lawOn := by
  have m₁ := hφ.mono.measurable
  have m₂ := hψ.mono.measurable
  rw [dist_pow_eq_integral_pow, joint_comp_eq_joint_map_eq_gt, joint_eq_map_eq_gt, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem dist_comp_pow_eq2 {φ : ℝ → ℝ} (h : Struct34 φ) (x : RFiltration L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.lawOn := by
  simpa only [comp_eq3, id_eq] using dist_comp_pow_eq_integral_sub_pow id φ struct8 h x

theorem lipschitzWith_comp_rFiltration_imp_rFiltration {φ : ℝ → ℝ} (h : Struct34 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : RFiltration L → RFiltration L) := by
  have m := h.mono.measurable
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, dist_pow_eq_integral_pow, dist_pow_eq_integral_pow, joint_comp_eq_joint_map_eq_gt, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (((memLp_eq_gt_one x y).sub (memLp_eq_gt_joint x y)).integrable_sq.const_mul _) (.of_forall fun p => ?_)
  have := pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2
  rwa [mul_pow, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at this

theorem lipschitzWith_one_aux (A : ℝ≥0) : LipschitzWith 1 (aux11 A : RFiltration L → RFiltration L) := by
  rw [show (aux11 A : RFiltration L → RFiltration L) = comp _ (struct_eq_gt_max_sub_min A) from funext (aux_eq_comp2 A _)]
  exact lipschitzWith_comp_rFiltration_imp_rFiltration _ (lipschitzWith_one_eq_gt A)

theorem dist_aux_pow_eq_integral_max_abs (A : ℝ≥0) (x : RFiltration L) : dist x (x.aux11 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.lawOn := by
  rw [aux_eq_comp2 A (struct_eq_gt_max_sub_min A), dist_comp_pow_eq2]
  simp only [sub_max_sub_min]

theorem le_mul_sqrt_real {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) : d ≤ δ * √(μ.real univ) := by
  refine le_of_sq_le_sq (h := ?_) (by positivity)
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [hf] with p hp using sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2

theorem dist_aux_le_mul_sqrt_totalOf {δ θ : ℝ} (hδ : 0 < δ) (x : RFiltration L) : dist x (x.aux26 δ θ hδ) ≤ δ * √(totalOf L) := by
  rw [aux_eq_comp hδ (struct_eq_gt_add_mul_sub_div hδ θ), ← real_univ_eq_totalOf x]
  refine le_mul_sqrt_real hδ.le (dist_comp_pow_eq2 _ x) (.of_forall fun a => ?_)
  obtain ⟨h₁, h₂⟩ := sub_add_mul_sub hδ θ a
  rwa [abs_of_nonneg h₁]

theorem dist_le_mul_sqrt_totalOf {x y : RFiltration L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.aux30 δ) (h₂ : y ≤ x.aux30 δ) :
    dist x y ≤ δ * √(totalOf L) := by
  have up := one_le_add h₁
  have down := one_le_add h₂
  rw [joint_eq_joint_map x y] at down
  rw [← joint_real_univ_eq x y]
  refine le_mul_sqrt_real hδ (dist_pow_eq_integral_pow x y) ?_
  filter_upwards [up, ae_of_ae_map measurable_swap.aemeasurable down] with p hp hq
  rw [Prod.fst_swap, Prod.snd_swap] at hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_eq_gt_aux_atTop (x : RFiltration L) : Tendsto (fun A : ℝ≥0 => aux11 A x) atTop (𝓝 x) := by
  have lim : Tendsto (fun A : ℝ≥0 => ∫ a, (max (|a| - A) 0) ^ 2 ∂x.lawOn) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.lawOn)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => a ^ 2) (.of_forall fun A => by fun_prop)
      (.of_forall fun A => .of_forall fun a => ?_) (memLp_lawOn x).integrable_sq (.of_forall fun a => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ A.2) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖a‖₊] with A hA
      rw [max_eq_right (sub_nonpos.2 (show |a| ≤ A from hA)), zero_pow two_ne_zero]
  simp only [← dist_aux_pow_eq_integral_max_abs, integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero, dist_comm] using lim.sqrt

end RFiltration.NSAuxAverageEq
end CoreLib
