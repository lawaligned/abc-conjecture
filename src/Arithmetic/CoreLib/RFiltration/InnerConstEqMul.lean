module

public import Arithmetic.CoreLib.RFiltration.RealIciEqStep
public import Arithmetic.CoreLib.RFiltration.LawOnEqJointMap

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib

namespace RFiltration
open MetricCone
variable {L : Type*} [ValLattice L]

theorem joint_aux_eq_joint (x y : RFiltration L) (c : ℝ) :
    joint (x.aux30 c) y = (joint x y).map fun p => (p.1 + c, p.2) :=
  joint_eq _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), aux_step_eq_step_sub, ← joint_real_ici_eq_step]
    congr 1
    ext p
    simp [Prod.le_def]

private theorem measurable_eq_gt_le (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem joint_indic_step_eq (x y : RFiltration L) (a : ℝ) :
    joint (indic (x.step a)) y = (joint x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
  joint_eq _ _ fun c b => by
    rw [map_measureReal_apply ((measurable_eq_gt_le a measurable_const measurable_const).prodMk measurable_snd)
      (measurableSet_Ici.prod measurableSet_Ici)]
    rcases le_or_gt c 0 with h₀ | h₀
    · rw [indic_step_eq_top _ h₀, top_inf_eq, ← joint_real_univ_ici x y]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
    rcases le_or_gt c 1 with h₁ | h₁
    · rw [indic_step_eq _ h₀ h₁, ← joint_real_ici_eq_step]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
    · rw [indic_step_eq_bot _ h₁, bot_inf_eq, ValLattice.val_bot, ← measureReal_empty (μ := joint x y)]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]

theorem average_eq_integral_one_joint (x y : RFiltration L) : x.average = ∫ p, p.1 ∂joint x y := by
  rw [average, ← joint_map_eq_lawOn2 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem average_eq_integral_joint (x y : RFiltration L) : y.average = ∫ p, p.2 ∂joint x y := by
  rw [average, ← joint_map_eq_lawOn x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_eq_gt_one_joint (x y : RFiltration L) : Integrable (fun p : ℝ × ℝ => p.1) (joint x y) :=
  (memLp_eq_gt_one x y).integrable one_le_two
theorem integrable_eq_gt_joint (x y : RFiltration L) : Integrable (fun p : ℝ × ℝ => p.2) (joint x y) :=
  (memLp_eq_gt_joint x y).integrable one_le_two
theorem integrable_eq_gt_one_mul_joint (x y : RFiltration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (joint x y) :=
  (memLp_eq_gt_one x y).integrable_mul (memLp_eq_gt_joint x y)

theorem inner__aux_eq_inner_ (x y : RFiltration L) (c : ℝ) : inner_ (x.aux30 c) y = inner_ x y + c * y.average := by
  rw [inner__eq, inner__eq, joint_aux_eq_joint, integral_map (by fun_prop) (by fun_prop), average_eq_integral_joint x y, ← integral_const_mul,
    ← integral_add (integrable_eq_gt_one_mul_joint x y) ((integrable_eq_gt_joint x y).const_mul c)]
  simp only [add_mul]

theorem inner__aux_eq_inner__add_mul_average (x y : RFiltration L) (c : ℝ) : inner_ x (y.aux30 c) = inner_ x y + c * x.average := by
  rw [inner__eq_inner_, inner__aux_eq_inner_, inner__eq_inner_]

theorem zero_rFiltration_aux_eq (c : ℝ) : (0 : RFiltration L).aux30 c = const c := by
  ext a; simp [zero_rFiltration_step_zero, const_rFiltration_step_eq_le_top_bot]

theorem inner__const_eq_mul (c : ℝ) (y : RFiltration L) : inner_ (const c) y = c * y.average := by
  rw [← zero_rFiltration_aux_eq, inner__aux_eq_inner_, inner__zero_eq_zero4, zero_add]

theorem aux_average_eq_average (x : RFiltration L) (c : ℝ) : (x.aux30 c).average = x.average + c * totalOf L := by
  rw [average_eq_integral_one_joint _ x, joint_aux_eq_joint, integral_map (by fun_prop) (by fun_prop), average_eq_integral_one_joint x x,
    integral_add (integrable_eq_gt_one_joint x x) (integrable_const c), integral_const, joint_real_univ_eq, smul_eq_mul, mul_comm]

theorem zero_average_eq_zero : (0 : RFiltration L).average = 0 := by
  simpa [inner__zero_eq_zero3] using (inner__const_eq_mul (L := L) 1 0).symm

theorem eq163 (c : ℝ) : (const c : RFiltration L).average = c * totalOf L := by
  rw [← zero_rFiltration_aux_eq, aux_average_eq_average, zero_average_eq_zero, zero_add]

theorem smul_average_eq_mul (t : ℝ≥0) (x : RFiltration L) : (t • x).average = t * x.average := by
  simpa [inner__const_eq_mul] using inner__smul_eq_mul_inner_2 t (const 1) x

theorem inner__indic_step_eq_integral_le_one (x y : RFiltration L) (a : ℝ) : inner_ (indic (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂joint x y := by
  rw [inner__eq, joint_indic_step_eq, integral_map
    ((measurable_eq_gt_le a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem indic_step_one_eq (S : L) : (indic S).step 1 = S := indic_step_eq S one_pos le_rfl

theorem inner__indic_step_indic (x y : RFiltration L) (a b : ℝ) :
    inner_ (indic (x.step a)) (indic (y.step b)) = val (x.step a ⊓ y.step b) := by
  have hm : Measurable fun p : ℝ × ℝ => (p.2, if a ≤ p.1 then (1 : ℝ) else 0) :=
    measurable_snd.prodMk (measurable_eq_gt_le a measurable_const measurable_const)
  have law : joint y (indic (x.step a)) = (joint x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
    rw [joint_eq_joint_map, joint_indic_step_eq, Measure.map_map measurable_swap
      ((measurable_eq_gt_le a measurable_const measurable_const).prodMk measurable_snd)]
    rfl
  rw [inner__eq_inner_, inner__indic_step_eq_integral_le_one, law, integral_map hm.aemeasurable
    (measurable_eq_gt_le b measurable_snd measurable_const).aestronglyMeasurable, ← joint_real_ici_eq_step,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext p
  by_cases h : a ≤ p.1 <;> by_cases h' : b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]

theorem inner__indic_eq (S T : L) : inner_ (indic S) (indic T) = val (S ⊓ T) := by
  simpa only [indic_step_one_eq] using inner__indic_step_indic (indic S) (indic T) 1 1

theorem indic_top_eq_const : indic (⊤ : L) = const 1 := by
  ext a; simp only [indic_step_eq_le, const_rFiltration_step_eq_le_top_bot]; split_ifs with h h' <;> first | rfl | linarith

theorem indic_bot_eq_zero : indic (⊥ : L) = 0 := by
  ext a; simp only [indic_step_eq_le, zero_rFiltration_step_zero, ite_self]

theorem indic_average_eq (S : L) : (indic S).average = val S := by
  simpa [indic_top_eq_const, inner__const_eq_mul] using inner__indic_eq ⊤ S

theorem nrm_indic_pow_eq (S : L) : nrm (indic S) ^ 2 = val S := by rw [← inner__eq_nrm_pow2, inner__indic_eq, inf_idem]

theorem nrm_pow_eq_integral (x : RFiltration L) : nrm x ^ 2 = ∫ a, a ^ 2 ∂x.lawOn := by
  have diag : joint x x = x.lawOn.map fun a => (a, a) := joint_eq _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← real_ici_eq_step]
    congr 1
    ext p
    simp
  rw [← inner__eq_nrm_pow2, inner__eq, diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem pushforward_lawOn_eq_lawOn {L' : Type*} [ValLattice L'] (f : L →o L') (fn94) (ht) (x : RFiltration L) : (pushforward f fn94 ht x).lawOn = x.lawOn :=
  lawOn_eq _ fun a => by rw [real_ici_eq_step, pushforward_step_eq_step, fn94]

theorem pushforward_average_eq_average {L' : Type*} [ValLattice L'] (f : L →o L') (fn94) (ht) (x : RFiltration L) :
    (pushforward f fn94 ht x).average = x.average := by rw [average, pushforward_lawOn_eq_lawOn, average]

theorem dist_pushforward_eq_dist2 {L' : Type*} [ValLattice L'] (f : L →o L') (fn94) (ht) (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : RFiltration L) : dist (pushforward f fn94 ht x) (pushforward f fn94 ht y) = dist x y := by
  simp only [dist_eq_sqrt_mul_integral_ioi_zero, fn87, ModularVal.rel, pushforward_step_eq_step, ← hi, fn94]

theorem dist_aux_eq_dist2 (x y : RFiltration L) (c : ℝ) : dist (x.aux30 c) (y.aux30 c) = dist x y := by
  have shift : ∀ (x y : RFiltration L) r, fn87 (x.aux30 c) (y.aux30 c) r = fn87 x y r := fun x y r => by
    rw [fn87, fn87, ← integral_sub_right_eq_self (fun a => ModularVal.rel (x.step a) (y.step (a - r))) c]
    simp only [aux_step_eq_step_sub, sub_right_comm]
  simp only [dist_eq_sqrt_mul_integral_ioi_zero, shift]

theorem mem_icc_sub {x : RFiltration L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.lawOn, a ∈ Icc (-R) R := by
  have low : ∀ᵐ a ∂x.lawOn, a ∉ Iio (-R) := by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [real_iio_eq_totalOf, h₁, totalOf, sub_self]
  have high : ∀ᵐ a ∂x.lawOn, ∀ q : ℚ, R < q → a ∉ Ici (q : ℝ) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : R < q
    · have : x.lawOn (Ici (q : ℝ)) = 0 := (measureReal_eq_zero_iff).1 (by rw [real_ici_eq_step, h₂ _ hq, ValLattice.val_bot])
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hq
  filter_upwards [low, high] with a ha hb
  refine ⟨not_lt.1 ha, not_lt.1 fun h => ?_⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
  exact hb q h₁ h₂.le

theorem nrm_pow_le_pow {x : RFiltration L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    nrm x ^ 2 ≤ R ^ 2 * totalOf L := by
  rw [nrm_pow_eq_integral, ← real_univ_eq_totalOf x, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (memLp_lawOn x).integrable_sq (integrable_const _) ?_
  filter_upwards [mem_icc_sub h₁ h₂] with a ha using sq_le_sq' ha.1 ha.2

private theorem integrable_eq_gt_zero (x y : RFiltration L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (joint x y)) := by
  have bound : Integrable (fun q : ℝ × ℝ × ℝ => q.2.2) ((volume.restrict (Ioc a b)).prod (joint x y)) :=
    (integrable_eq_gt_joint x y).comp_snd _
  refine bound.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
  · split_ifs <;> simp

theorem intervalIntegrable_eq_gt_inner_ (x y : RFiltration L) (a b : ℝ) :
    IntervalIntegrable (fun c => inner_ (indic (x.step c)) y) volume a b := by
  simp only [inner__indic_step_eq_integral_le_one]
  exact ⟨(integrable_eq_gt_zero x y a b).integral_prod_left, (integrable_eq_gt_zero x y b a).integral_prod_left⟩

theorem inner__eq_sub_mul {x : RFiltration L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥)
    (y : RFiltration L) : inner_ x y = -R * y.average + ∫ a in -R..R, inner_ (indic (x.step a)) y := by
  have range : ∀ᵐ p ∂joint x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [joint_map_eq_lawOn2]; exact mem_icc_sub h₁ h₂)
  have inner : ∀ᵐ p ∂joint x y, ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    filter_upwards [range] with p hp
    have : (fun a => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      ext a; simp [indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hp.2, setIntegral_const,
      Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  simp only [inner__indic_step_eq_integral_le_one]
  rw [intervalIntegral.integral_of_le (by linarith), integral_integral_swap (integrable_eq_gt_zero x y (-R) R),
    integral_congr_ae inner, integral_add (integrable_eq_gt_one_mul_joint x y) ((integrable_eq_gt_joint x y).const_mul R),
    integral_const_mul, ← average_eq_integral_joint, ← inner__eq]
  ring

end RFiltration

end CoreLib
