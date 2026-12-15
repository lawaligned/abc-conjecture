module

public import Arithmetic.CoreLib.Networks.RelZeroEqIntegralOfRealExpMax
public import Arithmetic.CoreLib.IntegralExpMul

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSAntiAntitoneEq

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : FintypeImpTagNamespace E E}
  (h : FintypeImpTagImpTag r) {ρ : ZeroImpSubUnitImp r} (W : zero2 ρ)
include h

theorem heightFn_smul_step_eq (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (heightFn h W (y • e)).step b = (heightFn h W e).step (b / y) := by
  rw [heightFn_step_eq_read, heightFn_step_eq_read, ← eq_smul_eq_smul_eq ρ e hy, mul_div_cancel₀ b hy.ne']

theorem joint_heightFn_smul_heightFn (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    RFiltration.joint (heightFn h W (s • ξ)) (heightFn h W (t • η)) =
      (RFiltration.joint (heightFn h W ξ) (heightFn h W η)).map fun p => (s * p.1, t * p.2) :=
  RFiltration.joint_eq _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), heightFn_smul_step_eq h W ξ hs,
      heightFn_smul_step_eq h W η ht, ← RFiltration.joint_real_ici_eq_step]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, div_le_iff₀' hs, div_le_iff₀' ht]

theorem heightFn_smul_lawOn_eq (e : E) {y : ℝ} (hy : 0 < y) : (heightFn h W (y • e)).lawOn = (heightFn h W e).lawOn.map (y * ·) :=
  RFiltration.lawOn_eq _ fun b => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, heightFn_smul_step_eq h W e hy, ← RFiltration.real_ici_eq_step]
    congr 1
    ext x
    simp [div_le_iff₀' hy]

theorem heightFn_sub_lawOn_eq (e : E) : (heightFn h W (-e)).lawOn = (heightFn h W e).lawOn.map fun x => -x := by
  have tail_neg : ∀ c, ((heightFn h W e).lawOn.map fun x => -x).real (Ici c) = (heightFn h W e).lawOn.real (Iic (-c)) :=
    fun c => by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
      congr 1
      ext x
      simp
  have lower : ∀ b, (heightFn h W e).lawOn.real (Iio b) = 1 - theorem3 ρ e b := fun b => by
    rw [RFiltration.real_iio_eq_totalOf, totalOf_sub_unit_eq_one h, heightFn_step_eq_read, read_unit_zero_eq_theorem]
  refine eq180 (fun c c' hc => ?_) fun c c' hc => ?_
  · have := theorem_add_theorem_sub h ρ e (neg_lt_neg hc)
    rw [neg_neg] at this
    rw [heightFn_real_ici_eq, tail_neg]
    exact le_trans (by rw [lower]; linarith) (measureReal_mono Iio_subset_Iic_self)
  · have := one_le_theorem_add h ρ e (-c)
    rw [neg_neg] at this
    rw [heightFn_real_ici_eq, tail_neg]
    exact (measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))).trans (by rw [lower]; linarith)

theorem integral_ofReal_exp_mul (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(heightFn h W e).lawOn = ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ (e : E) {t : ℝ}, 0 < t → ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(heightFn h W e).lawOn =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := integral_ofReal_exp_heightFn h W (t • e)
    rwa [heightFn_smul_lawOn_eq h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul, Real.norm_of_nonneg ht.le]
      at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (neg_pos.2 ht)
    rw [heightFn_sub_lawOn_eq, lintegral_map (by fun_prop) (by fun_prop)] at this
    simpa using this
  · simp
  · exact pos e ht

theorem integrable_eq_gt_exp_mul_heightFn_lawOn (e : E) (t : ℝ) : Integrable (fun x => Real.exp (t * x)) (heightFn h W e).lawOn :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
    (by rw [integral_ofReal_exp_mul]; exact ENNReal.ofReal_ne_top)

theorem integral_exp_mul_heightFn (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(heightFn h W e).lawOn = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop),
    integral_ofReal_exp_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem heightFn_lawOn_eq_gaussianReal (e : E) : (heightFn h W e).lawOn = (gaussianReal 0 1).map (‖e‖ * ·) := by
  refine Measure.map_id.symm.trans (map_eq_map measurable_id (by fun_prop) (integrable_eq_gt_exp_mul_heightFn_lawOn h W e)
    (funext fun t => ?_))
  simp only [mgf, id, ← mul_assoc]
  rw [integral_exp_mul_heightFn, integral_exp_mul_gaussianReal]

theorem heightFn_average_eq_zero (e : E) : (heightFn h W e).average = 0 := by
  rw [RFiltration.average, heightFn_lawOn_eq_gaussianReal, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal,
    mul_zero]

theorem heightFn_step_heightFn_step (ξ η : E) (a b : ℝ) : (heightFn h W ξ).step a ⊓ (heightFn h W η).step b =
    W.read Unit (ρ.eq7 ξ a ⟨0, 0⟩ ⊓ ρ.eq7 η b ⟨0, 0⟩) :=
  (field130 W (zero_le21 ρ _ _ _) (zero_le_zero6 ρ _ _ _) (zero_le21 ρ _ _ _) (zero_le_zero6 ρ _ _ _)).symm

theorem heightFn_add_lawOn_eq (ξ η : E) :
    (heightFn h W (ξ + η)).lawOn = (RFiltration.joint (heightFn h W ξ) (heightFn h W η)).map fun p => p.1 + p.2 := by
  refine RFiltration.lawOn_eq_joint_map_eq_gt_one (fun a b => ?_) (by simp [heightFn_average_eq_zero])
  rw [heightFn_step_heightFn_step, heightFn_step_eq_read]
  exact (W.read Unit).mono (h.zero_le_add_zero ρ ξ η 0 a b)

theorem integralExp_joint_heightFn_eq (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    integralExpMul (RFiltration.joint (heightFn h W ξ) (heightFn h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := integral_exp_mul_heightFn h W (s • ξ + t • η) 1
  rw [heightFn_add_lawOn_eq, joint_heightFn_smul_heightFn h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa only [one_mul, integralExpMul] using this

theorem integrableEq_joint_heightFn (ξ η : E) : IntegrableEqGt (RFiltration.joint (heightFn h W ξ) (heightFn h W η)) := by
  refine integrableEq (fun s => ?_) fun t => ?_
  · have := integrable_eq_gt_exp_mul_heightFn_lawOn h W ξ s
    rw [← RFiltration.joint_map_eq_lawOn2 _ (heightFn h W η)] at this
    exact this.comp_measurable measurable_fst
  · have := integrable_eq_gt_exp_mul_heightFn_lawOn h W η t
    rw [← RFiltration.joint_map_eq_lawOn (heightFn h W ξ)] at this
    exact this.comp_measurable measurable_snd

theorem joint_heightFn_eq_gaussianReal (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : RFiltration.joint (heightFn h W ξ) (heightFn h W η) = gaussianRealZeroOneProdGaussianReal p q s := by
  refine eq92 (integrableEq_joint_heightFn h W ξ η) (integrableEq_gaussianReal p q s) fun a ha b hb => ?_
  rw [integralExp_joint_heightFn_eq h W ξ η ha hb, integralExp_gaussianReal_eq_exp, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, ← hp, ← hq, ← hs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  ring

end CoreLib.Networks.NSAntiAntitoneEq
