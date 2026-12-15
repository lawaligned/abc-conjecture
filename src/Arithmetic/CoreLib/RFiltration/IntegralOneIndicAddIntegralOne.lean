module

public import Arithmetic.CoreLib.RFiltration.StructIndicatorOne
public import Arithmetic.CoreLib.RFiltration.AuxStepEqFilter
public import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.RFiltration.NSFilterEqGt
variable {L : Type*} [ValLattice L]

def integralOneMul (x y : RFiltration L) : ℝ := ∫ p, p.1 * p.2 ∂joint x y

private theorem integrable_eq_gt_one_joint (x y : RFiltration L) : Integrable (fun p : ℝ × ℝ => p.1) (joint x y) :=
  (memLp_eq_gt_one x y).integrable one_le_two

private theorem integrable_eq_gt_mul2 (x y : RFiltration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (joint x y) :=
  (memLp_eq_gt_one x y).integrable_mul (memLp_eq_gt_joint x y)

theorem integralOne_indic_iSup_mem (z x : RFiltration L) {U : Set ℝ} (hU : IsUpperSet U) :
    integralOneMul z (indic (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂joint z x := by
  have law := joint_comp_eq_joint_map_eq_gt _ _ struct8 (struct_indicator_one hU) z x
  rw [comp_eq3] at law
  have field91 : Measurable fun p : ℝ × ℝ => (id p.1, U.indicator (1 : ℝ → ℝ) p.2) :=
    measurable_fst.prodMk ((struct_indicator_one hU).mono.measurable.comp measurable_snd)
  rw [integralOneMul, indic_iSup_mem_step x hU, law, integral_map field91.aemeasurable (by fun_prop)]
  rfl

theorem integralOne_indic_step_eq (z x : RFiltration L) (a : ℝ) :
    integralOneMul z (indic (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂joint z x := by
  rw [← iSup_mem_ici_step, integralOne_indic_iSup_mem z x (isUpperSet_Ici a)]
  simp only [indicator_apply, mem_Ici, Pi.one_apply]

theorem integralOne_indic_top_eq (z x : RFiltration L) : integralOneMul z (indic ⊤) = ∫ p, p.1 ∂joint z x := by
  simpa [x.top] using integralOne_indic_iSup_mem z x isUpperSet_univ

theorem integralOne_eq_integralIoi_eq (z x : RFiltration L) : integralOneMul z x = integralIoiZeroStepAdd (fun S => integralOneMul z (indic S)) x := by
  simp only [integralIoiZeroStepAdd, integralOne_indic_step_eq, integralOne_indic_top_eq z x]
  rw [integral_ioi_zero_add (integrable_eq_gt3 measurable_snd measurable_fst (integrable_eq_gt_one_joint z x) (integrable_eq_gt_mul2 z x)),
    integral_mul_le_one measurable_snd measurable_fst (integrable_eq_gt_one_joint z x) (integrable_eq_gt_mul2 z x), integralOneMul]

private theorem integral_one_le_one (z : RFiltration L) (S : L) (a : ℝ) :
    ((∫ p, (if 1 ≤ p.2 then 1 else 0) * (if a ≤ p.1 then 1 else 0) ∂joint z (indic S)) -
      if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then 1 else 0) ∂joint z (indic S) else 0) =
    val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
  have one : (indic S).step 1 = S := indic_step_eq S one_pos le_rfl
  congr 1
  · rw [← one, ← joint_real_ici_eq_step, one, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : a ≤ p.1 <;> by_cases h' : 1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
  · congr 1
    rw [← one, ← joint_real_univ_ici z, one, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h' : 1 ≤ p.2 <;> simp [indicator, h']

theorem integrable_eq_gt_step2 (z : RFiltration L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      integralOneMul z (indic S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have field91 : Measurable fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have int : Integrable (fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0) (joint z (indic S)) :=
    (integrable_const (1 : ℝ)).indicator hs
  have integralIn2 : Integrable (fun p : ℝ × ℝ => (if 1 ≤ p.2 then (1 : ℝ) else 0) * p.1) (joint z (indic S)) :=
    ((integrable_eq_gt_one_joint z (indic S)).indicator hs).congr (.of_forall fun p => by simp [indicator])
  simp only [← integral_one_le_one]
  refine ⟨integrable_eq_gt3 measurable_fst field91 int integralIn2, ?_⟩
  rw [integral_mul_le_one measurable_fst field91 int integralIn2]
  simpa only [indic_step_eq S one_pos le_rfl, mul_comm] using integralOne_indic_step_eq z (indic S) 1

theorem integralOne_indic_bot_eq (z : RFiltration L) : integralOneMul z (indic ⊥) = 0 := by
  simp [(integrable_eq_gt_step2 z ⊥).2, ValLattice.val_bot]

theorem integralOne_indic_add_integralOne (z : RFiltration L) (S T : L) :
    integralOneMul z (indic S) + integralOneMul z (indic T) ≤ integralOneMul z (indic (S ⊔ T)) + integralOneMul z (indic (S ⊓ T)) := by
  simp only [(integrable_eq_gt_step2 z _).2]
  rw [← integral_add (integrable_eq_gt_step2 z _).1 (integrable_eq_gt_step2 z _).1,
    ← integral_add (integrable_eq_gt_step2 z _).1 (integrable_eq_gt_step2 z _).1]
  refine integral_mono ((integrable_eq_gt_step2 z _).1.add (integrable_eq_gt_step2 z _).1)
    ((integrable_eq_gt_step2 z _).1.add (integrable_eq_gt_step2 z _).1) fun a => ?_
  have h₁ := ModularVal.add_le_add9 (z.step a) S T
  have h₂ := ModularVal.modular S T
  dsimp only
  split_ifs <;> linarith

theorem integralOne_add_integralOne_le_integralOne_aux (z : RFiltration L) {x y : RFiltration L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    integralOneMul z x + integralOneMul z y ≤ integralOneMul z (aux16 x y) := by
  rw [integralOne_eq_integralIoi_eq z x, integralOne_eq_integralIoi_eq z y, integralOne_eq_integralIoi_eq z (aux16 x y)]
  exact integralIoi_add_integralIoi_le_integralIoi_aux _ ⊤ (integralOne_indic_bot_eq z) (fun S _ T _ => integralOne_indic_add_integralOne z S T) hx hy (fun _ => trivial)
    fun _ => trivial

end CoreLib.RFiltration.NSFilterEqGt
