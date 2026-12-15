module

public import Arithmetic.CoreLib.RFiltration.DistIndicEqSqrt
public import Arithmetic.CoreLib.MetricCone.NrmEqNrmAnd

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.RFiltration.NSAbsZeroAbs
open MetricCone
variable {L : Type*} [ValLattice L]

variable {x x' : RFiltration L}

theorem opposite_iff_joint_one : Opposite x x' ↔ ∀ᵐ p ∂joint x x', p.1 + p.2 = 0 := by
  constructor
  · intro h
    have zero : ∀ᵐ a ∂(0 : RFiltration L).lawOn, a ∈ Icc (-0 : ℝ) 0 :=
      mem_icc_sub (const_rFiltration_step_eq_top (by simp)) fun a ha => const_rFiltration_step_eq ha
    rw [← h, lawOn_eq_joint_map] at zero
    filter_upwards [ae_of_ae_map (by fun_prop) zero] with p hp using by simpa using hp
  · intro h
    refine nrm_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [nrm_pow_eq_integral, lawOn_eq_joint_map, integral_map (by fun_prop) (by fun_prop)]
    exact integral_eq_zero_of_ae (h.mono fun p hp => by simp [hp])

theorem joint_eq_map_eq_gt_sub (h : Opposite x x') : joint x x' = x.lawOn.map fun a => (a, -a) := by
  rw [← joint_map_eq_lawOn2 x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [opposite_iff_joint_one.1 h] with p hp using Prod.ext rfl (eq_neg_of_add_eq_zero_right hp)

theorem lawOn_eq_map_neg (h : Opposite x x') : x'.lawOn = x.lawOn.map Neg.neg := by
  rw [← joint_map_eq_lawOn x x', joint_eq_map_eq_gt_sub h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem average_eq_sub_average (h : Opposite x x') : x'.average = -x.average := by
  rw [average, lawOn_eq_map_neg h, integral_map (by fun_prop) (by fun_prop), integral_neg, average]

theorem step_sub_eq_real (h : Opposite x x') (a b : ℝ) : val (x.step a ⊓ x'.step (-b)) = x.lawOn.real (Icc a b) := by
  rw [← joint_real_ici_eq_step, joint_eq_map_eq_gt_sub h, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext s
  simp [Prod.le_def]

theorem totalOf_le_step_add (h : Opposite x x') (a : ℝ) : totalOf L ≤ val (x.step a) + val (x'.step (-a)) := by
  have e : val (x'.step (-a)) = x.lawOn.real (Iic a) := by
    rw [← real_ici_eq_step, lawOn_eq_map_neg h, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext s
    simp
  have := measureReal_mono (μ := x.lawOn) (Iio_subset_Iic_self (a := a))
  rw [real_iio_eq_totalOf] at this
  linarith

theorem step_sub_eq_bot (h : Opposite x x') {a b : ℝ} (hab : x.lawOn (Icc a b) = 0) : x.step a ⊓ x'.step (-b) = ⊥ :=
  ValLattice.eq_bot6 (by rw [step_sub_eq_real h, Measure.real, hab, ENNReal.toReal_zero])

private theorem eq_add10 {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  rw [← ModularVal.modular, h, ValLattice.val_bot, add_zero]

theorem isCompl_step_sub (h : Opposite x x') {a : ℝ} (ha : x.lawOn {a} = 0) : IsCompl (x.step a) (x'.step (-a)) := by
  have h6 := step_sub_eq_bot h (a := a) (b := a) (by rwa [Icc_self])
  exact .of_eq h6 (ValLattice.eq_top6 (by rw [eq_add10 h6]; exact totalOf_le_step_add h a))

theorem isCompl_step_iSup_mem (h : Opposite x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have h6 : ∀ c < a, x.step a ⊓ x'.step (-c) = ⊥ := fun c hc =>
    step_sub_eq_bot h (by rw [Icc_eq_empty hc.not_ge, measure_empty])
  refine .of_eq ?_ (ValLattice.eq_top6 ?_)
  · have : Nonempty (Ioi (-a)) := ⟨⟨-a + 1, by simp⟩⟩
    have dir : Directed (· ≤ ·) fun b : Ioi (-a) => x'.step b :=
      (x'.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [iSup_subtype', ValLattice.iSup_eq_iSup3 dir]
    exact iSup_eq_bot.2 fun b => by simpa using h6 (-b) (neg_lt.1 b.2)
  · rw [← add_le_add_iff_right (val (x.step a))]
    refine le38 (f := fun _ => totalOf L + val (x.step a)) (.of_forall fun c hc => ?_) tendsto_const_nhds
      ((tendsto_eq_gt_step_lt_step x a).const_add _)
    have h₁ := eq_add10 (h6 c hc)
    have h₂ := le79 (sup_le_sup_left
      (le_iSup₂ (f := fun b (_ : b ∈ Ioi (-a)) => x'.step b) (-c) (neg_lt_neg hc)) (x.step a))
    linarith [totalOf_le_step_add h c]

private theorem not_le_one_and {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂joint x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have meet : (joint x x').real (Ici a ×ˢ Ici b) = 0 := by rw [joint_real_ici_eq_step, h.inf_eq_bot, ValLattice.val_bot]
  have m₁ : MeasurableSet (Ici a ×ˢ (univ : Set ℝ)) := measurableSet_Ici.prod .univ
  have m₂ : MeasurableSet ((univ : Set ℝ) ×ˢ Ici b) := .prod .univ measurableSet_Ici
  have join : (joint x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    have e := measureReal_union_add_inter (μ := joint x x') (s := Ici a ×ˢ univ) m₂
    rw [prod_inter_prod, inter_univ, univ_inter, meet, joint_real_ici_univ, joint_real_univ_ici,
      ← eq_add10 h.inf_eq_bot, h.sup_eq_top, add_zero] at e
    rw [measureReal_compl (m₁.union m₂), e, joint_real_univ_eq, totalOf, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 meet),
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 join)] with p h₁ h₂
  exact ⟨h₁, (not_not.1 h₂).imp And.left And.right⟩

theorem opposite4 {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : Opposite x x' := by
  obtain ⟨E, sub, count, hE⟩ := hD.exists_countable_dense_subset
  refine opposite_iff_joint_one.2 ?_
  filter_upwards [(ae_ball_iff count).2 fun a ha => not_le_one_and (h a (sub ha))] with p hp
  rcases lt_trichotomy (-p.2) p.1 with hlt | heq | hlt
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    exact absurd ⟨h₂.le, by linarith⟩ (hp a ha).1
  · linarith
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    rcases (hp a ha).2 with h₃ | h₃ <;> linarith

theorem opposite_comp (h : Opposite x x') (φ : ℝ → ℝ) (hφ : Struct34 φ) (hφ' : Struct34 fun a => -φ (-a)) :
    Opposite (comp φ hφ x) (comp _ hφ' x') := by
  have field91 : Measurable fun p : ℝ × ℝ => (φ p.1, -φ (-p.2)) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hφ'.mono.measurable.comp measurable_snd)
  rw [opposite_iff_joint_one, joint_comp_eq_joint_map_eq_gt, ae_map_iff field91.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [opposite_iff_joint_one.1 h] with p hp
  rw [neg_eq_of_add_eq_zero_left hp, add_neg_cancel]

theorem lawOn_eq_zero (x : RFiltration L) : ∀ᵐ a, x.lawOn {a} = 0 := by
  have count : {a | 0 < x.lawOn {a}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun a => measurableSet_singleton a)
      fun _ _ h => disjoint_singleton.2 h
  filter_upwards [count.ae_notMem volume] with a ha using nonpos_iff_eq_zero.1 (not_lt.1 ha)

end CoreLib.RFiltration.NSAbsZeroAbs
