module

public import Arithmetic.CoreLib.ModP.EqvEqGtInv
public import Arithmetic.CoreLib.ModP.ImpGeZeroDivMeasurable

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEq20
open MetricCone Convexity VecImpCovec NSAnd5
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}

def ltDivOmit (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem measurable_ltDiv : Measurable (ltDivOmit p) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)
omit [Fact p.Prime] in
theorem ltDiv_mem_ico_one {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) : ltDivOmit p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold ltDivOmit
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), ((div_le_iff₀' hp).2 hx.2).trans_lt h₂⟩
def pull (γ : ImpGeZeroDivMeasurable (p := p)) (x : ℝ) : ℝ := γ.1 (ltDivOmit p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : VecImpCovec a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (ltDivOmit p)
theorem integral_pull_mul_pull (γ γ' : ImpGeZeroDivMeasurable (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hm : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [m, integral_map measurable_ltDiv.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring
theorem indicator_eq_gt_one [IsAlgClosed K] (hM : M.totalOf = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).NrmStarOne := by
  have a₁ : And2 S.n fun _ => 1 := .const zero_le_one
  refine NrmStarOne.eq7 hM (S.J.aux402 (a₁.indicator2 hA) (a₁.indicator2 hA.compl) a₁
    (.of_forall fun x => (indicator_self_add_compl_apply A (fun _ => 1) x).symm)) ?_ S.field124
  rw [S.J.inner_ (a₁.indicator2 hA) (a₁.indicator2 hA.compl)]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem and_pull (γ : ImpGeZeroDivMeasurable (p := p)) : And2 S.n (pull γ) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine .and3 ((γ.2.1.comp measurable_ltDiv).coe_nnreal_real.mul measurable_inv) C (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hx0 : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx1)
  have hγ : (γ.1 (ltDivOmit p x) : ℝ) ≤ C := hC ⟨_, ltDiv_mem_ico_one h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (γ.1 _).2 hx0, (mul_le_of_le_one_right (γ.1 _).2 (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem pull_nrmStar [IsAlgClosed K] (hM : M.totalOf = 1) (I : Set ℝ) (γ : ImpGeZeroDivMeasurable (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).NrmStarOne := by
  have hp : (0 : ℝ) < p := by linarith
  have a₁ : And2 S.n fun _ => 1 := .const zero_le_one
  let T := {x | γ.1 (ltDivOmit p x) ≠ 0}
  have hT : MeasurableSet T := (γ.2.1.comp measurable_ltDiv) (measurableSet_singleton 0).compl
  have hA : MeasurableSet (T ∩ Iio (p : ℝ)) := hT.inter measurableSet_Iio
  have hB : MeasurableSet (T ∩ Ici (p : ℝ)) := hT.inter measurableSet_Ici
  have arg16 := (a₁.indicator2 hB).smul ((p : ℝ≥0) ^ (-1 : ℤ))
  refine NrmStarOne.aux16 hM (S.J.aux402 (a₁.indicator2 hA) arg16 (S.and_pull h₁ h₂ γ) ?_) ?_ (S.indicator_eq_gt_one hM hA)
    (((S.indicator_eq_gt_one hM hB).ge_zero_pow_smul hM (-1)).congr hM
      (eqv4 (S.J.eqv_smul _ (a₁.indicator2 hB) arg16 (.of_forall fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases h6 : x ∈ T
    · have hw : (γ.1 (ltDivOmit p x) : ℝ) = ltDivOmit p x := by
        have hI : ltDivOmit p x ∈ I := mem_of_indicator_ne_zero (h _ ▸ show γ.1 (ltDivOmit p x) ≠ 0 from h6)
        rw [h, indicator_of_mem hI, Real.coe_toNNReal _ (zero_le_one.trans (ltDiv_mem_ico_one h₁ h₂ hx).1)]
      rw [pull, hw, ltDivOmit]
      by_cases hxp : x < p
      · simp [h6, hxp, hx0]
      · simp only [hxp, ite_false, mem_inter_iff, h6, mem_Iio, and_false, not_false_eq_true, indicator_of_notMem,
          mem_Ici, not_lt.1 hxp, and_self, indicator_of_mem, zpow_neg, zpow_one, NNReal.coe_inv, NNReal.coe_natCast]
        field_simp
        ring
    · have h0 : γ.1 (ltDivOmit p x) = 0 := not_not.1 h6
      simp [pull, h6, h0]
  · rw [S.J.inner_ (a₁.indicator2 hA) arg16]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x < p <;> simp [hx]

include S in
theorem aux39 [IsAlgClosed K] (hM : M.totalOf = 1) : Nonempty (MeasureFinIsFiniteMeasureSuppIco X) := by
  have hlo : 0 < lo := zero_lt_one.trans h₁
  have hz := S.and_eq_gt_inv hlo
  have hγ := S.and_pull h₁ h₂
  have hfin : IsFiniteMeasure (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal) :=
    isFiniteMeasure_withDensity_ofReal (hz.integrable_eq_gt_mul2 hz).hasFiniteIntegral
  refine ⟨{ m := S.m
            fin := by unfold m; infer_instance
            supp := ?_
            field44 := fun γ => S.J.I (pull γ)
            add := fun γ γ' arg49 h => S.J.aux402 (hγ _) (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, add_mul])
            smul := fun c γ γ' h => S.J.eqv_smul c (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, mul_assoc])
            inner__eq := fun γ γ' => (S.J.inner_ (hγ _) (hγ _)).trans (S.integral_pull_mul_pull γ γ')
            one := eqv3 (S.J.eqv2 hz (hγ _) (.of_forall fun x => by simp [pull, ImpGeZeroDivMeasurable.const])) (S.eqv_eq_gt_inv hlo)
            setImpGeOne := S.pull_nrmStar h₁ h₂ hM }⟩
  rw [m, Measure.map_apply measurable_ltDiv measurableSet_Ico.compl]
  exact withDensity_absolutelyContinuous _ _ (S.supp.mono fun x hx => ltDiv_mem_ico_one h₁ h₂ hx)
end Spec

end CoreLib.ModP.NSEq20
