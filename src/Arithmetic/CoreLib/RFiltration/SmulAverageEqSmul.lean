module

public import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage
public import Arithmetic.CoreLib.RFiltration.AverageEqZero

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
open MetricCone ModularVal
variable {L : Type*} [ValLattice L] {s s' : ℝ → L} {x y : RFiltration L}

structure Struct12 (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem Eq5.fn196 {R : ℝ} (h : Eq5 x R) : Struct12 x.step :=
  ⟨x.anti, ⟨_, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by simp)⟩⟩

theorem struct_step (h : (range x.step).Finite) : Struct12 x.step :=
  let ⟨_, hR⟩ := aux152 h
  hR.fn196

theorem Struct12.and2 (h : Struct12 s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  refine ⟨|a| + |b|, by positivity, fun c hc => top_le_iff.1 (ha ▸ h.anti ?_),
    fun c hc => le_bot_iff.1 (hb ▸ h.anti ?_)⟩
  · linarith [neg_abs_le a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]

theorem Struct12.aux36 (h : Struct12 s) (c : ℝ) : Struct12 fun a => s (a - c) := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  exact ⟨fun _ _ e => h.anti (sub_le_sub_right e c), ⟨a + c, by simpa⟩, ⟨b + c, by simpa⟩⟩

theorem Struct12.aux41 (h : Struct12 s) (h' : Struct12 s') : Struct12 fun a => s a ⊓ s' a := by
  obtain ⟨R, -, low, high⟩ := h.and2
  obtain ⟨R', -, h6, -⟩ := h'.and2
  refine ⟨h.anti.inf h'.anti, ⟨min (-R) (-R'), ?_⟩, ⟨R, by rw [high R le_rfl, bot_inf_eq]⟩⟩
  rw [low _ (min_le_left _ _), h6 _ (min_le_right _ _), inf_idem]

theorem Struct12.aux20 (h : Struct12 s) (h' : Struct12 s') : Struct12 fun a => s a ⊔ s' a := by
  obtain ⟨R, -, low, high⟩ := h.and2
  obtain ⟨R', -, -, h8⟩ := h'.and2
  refine ⟨h.anti.sup h'.anti, ⟨-R, by rw [low _ le_rfl, top_sup_eq]⟩, ⟨max R R', ?_⟩⟩
  rw [high _ (le_max_left _ _), h8 _ (le_max_right _ _), sup_idem]

def fn162 (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then totalOf L else 0

theorem Struct12.integrable5 (h : Struct12 s) : Integrable (fn162 s) := by
  obtain ⟨R, hR, low, high⟩ := h.and2
  have h₁ : Antitone fun a => val (s a) := fun a b e => ModularVal.le79 (h.anti e)
  have h₂ : Antitone fun a : ℝ => if a < 0 then totalOf L else 0 := fun a b e => by
    dsimp only
    split_ifs with hb ha ha
    exacts [le_rfl, absurd (e.trans_lt hb) ha, ValLattice.zero_le_totalOf, le_rfl]
  have int : IntegrableOn (fn162 s) (Icc (-R) R) := ((h₁.antitoneOn _).integrableOn_isCompact isCompact_Icc).sub
    ((h₂.antitoneOn _).integrableOn_isCompact isCompact_Icc)
  refine int.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [fn162, low a (not_le.1 h).le, ite_eq_left (by linarith), totalOf, sub_self]
  · rw [fn162, high a (not_le.1 h).le, ite_eq_right (by linarith), ValLattice.val_bot, sub_self]

theorem rel_eq_sub_eq (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = fn162 s a - fn162 (fun a => s a ⊓ s' a) a := by
  rw [rel, fn162, fn162]; ring

theorem rel_eq_gt_sub2 (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = fn162 (fun a => s a ⊔ s' a) a - fn162 s' a := by
  rw [rel_eq_sub, fn162, fn162]; ring

theorem Struct12.integrable_eq_gt_rel2 (h : Struct12 s) (h' : Struct12 s') : Integrable fun a => rel (s a) (s' a) := by
  simp only [rel_eq_sub_eq s s']
  exact h.integrable5.sub (h.aux41 h').integrable5

theorem Struct12.integral_rel_eq_integral (h : Struct12 s) (h' : Struct12 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, fn162 s a) - ∫ a, fn162 (fun a => s a ⊓ s' a) a := by
  simp only [rel_eq_sub_eq s s']
  exact integral_sub h.integrable5 (h.aux41 h').integrable5

theorem Struct12.integral_rel_eq_integral_eq_gt_sub (h : Struct12 s) (h' : Struct12 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, fn162 (fun a => s a ⊔ s' a) a) - ∫ a, fn162 s' a := by
  simp only [rel_eq_gt_sub2 s s']
  exact integral_sub (h.aux20 h').integrable5 h'.integrable5

theorem zero_rFiltration_zero : Eq5 (0 : RFiltration L) 0 :=
  ⟨fun a ha => const_rFiltration_step_eq_top (by simpa using ha), fun _ ha => const_rFiltration_step_eq ha⟩

theorem integral_zero_rFiltration_step : ∫ a, fn162 (0 : RFiltration L).step a = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
  · rw [fn162, zero_rFiltration_step_zero, ite_eq_left h.le, ite_eq_left h, totalOf, sub_self, Pi.zero_apply]
  · rw [fn162, zero_rFiltration_step_zero, ite_eq_right h.not_ge, ite_eq_right h.not_gt, ValLattice.val_bot, sub_self, Pi.zero_apply]

theorem Struct12.average_eq2 (h : Struct12 x.step) : x.average = ∫ a, fn162 x.step a := by
  have h₀ : Struct12 (0 : RFiltration L).step := zero_rFiltration_zero.fn196
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (joint x 0) := (integrable_eq_gt_one_joint x 0).sub (integrable_eq_gt_joint x 0)
  have pos := integral_max_one_sub x 0
  have neg := integral_max_one_sub 0 x
  rw [joint_eq_joint_map x 0, integral_map measurable_swap.aemeasurable (by fun_prop), h₀.integral_rel_eq_integral h,
    integral_zero_rFiltration_step] at neg
  rw [h.integral_rel_eq_integral h₀] at pos
  have diff : ∫ p, (max (p.1 - p.2) 0 - max (-(p.1 - p.2)) 0) ∂joint x 0 = x.average := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
    rw [integral_sub (integrable_eq_gt_one_joint x 0) (integrable_eq_gt_joint x 0), ← average_eq_integral_one_joint, ← average_eq_integral_joint, zero_average_eq_zero, sub_zero]
  have integralIn2 : Integrable (fun p : ℝ × ℝ => max (-(p.1 - p.2)) 0) (joint x 0) := int.neg.pos_part
  rw [integral_sub int.pos_part integralIn2, pos] at diff
  simp only [Prod.fst_swap, Prod.snd_swap, inf_comm ((0 : RFiltration L).step _)] at neg
  simp only [neg_sub, neg] at diff
  linarith

theorem Struct12.integrableOn_ioi_zero3 (hx : Struct12 x.step) (hy : Struct12 y.step) : IntegrableOn (fn87 x y) (Ioi 0) := by
  obtain ⟨R, hR, low, high⟩ := hx.and2
  obtain ⟨R', hR', h6, h8⟩ := hy.and2
  have e3 : Eq5 x (R + R') := ⟨fun a ha => low a (by linarith), fun a ha => high a (by linarith)⟩
  have oneEqAnd : Eq5 y (R + R') := ⟨fun a ha => h6 a (by linarith), fun a ha => h8 a (by linarith)⟩
  have anti : Antitone (fn87 x y) := fun r r' e =>
    integral_mono (hx.integrable_eq_gt_rel2 (hy.aux36 r')) (hx.integrable_eq_gt_rel2 (hy.aux36 r)) fun a =>
      rel_le_rel3 _ (y.anti (sub_le_sub_left e a))
  refine Integrable.mono' (g := (Ioc 0 (2 * (R + R'))).indicator fun _ => 2 * (R + R') * totalOf L)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
    anti.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  rw [Real.norm_of_nonneg (zero_le63 x y r)]
  refine le_ioc_zero_mul e3 oneEqAnd (fun a => ?_) hr
  rw [rel]
  linarith [ValLattice.le_totalOf2 (x.step a), ValLattice.zero_le28 (x.step a ⊓ y.step a)]

theorem step_eq_step3 (hx : (range x.step).Finite) : ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  have anti : Antitone fun a => val (x.step a) := fun a b e => ModularVal.le79 (x.anti e)
  filter_upwards [compl_mem_ae_iff.2 (anti.countable_not_continuousAt.measure_zero volume)] with a ha
  have cont : ContinuousAt (fun a => val (x.step a)) a := not_not.1 ha
  have fin : ((val '' range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  filter_upwards [cont.eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with b hb
  have e : val (x.step b) = val (x.step a) := by
    by_contra ne
    exact hb ⟨mem_image_of_mem _ (mem_range_self b), ne⟩
  rcases le_total a b with h | h
  · exact eq179 (x.anti h) e.ge
  · exact (eq179 (x.anti h) e.le).symm

theorem dense_rFiltration_abs_range_step_finite : Dense {y : RFiltration L | (range y.step).Finite} :=
  Metric.dense_iff.2 fun x _ hε =>
    let ⟨y, _, hy, _, h⟩ := range_step_finite_and x hε
    ⟨y, by rwa [Metric.mem_ball, dist_comm], hy⟩

theorem range_aux_step_finite2 (hx : (range x.step).Finite) (c : ℝ) : (range (x.aux30 c).step).Finite :=
  hx.subset (range_subset_iff.2 fun a => mem_range_self (a - c))

theorem finite3 : (range (0 : RFiltration L).step).Finite :=
  (toFinite {⊤, ⊥}).subset (range_subset_iff.2 fun a => by rw [zero_rFiltration_step_zero]; split_ifs <;> simp)

theorem range_smul_step_finite (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_ge_zero_smul]; exact finite3
  · exact hx.subset (range_subset_iff.2 fun a => ⟨a / t, (smul_step_step ht x a).symm⟩)

theorem isometry_rFiltration_eq_gt (c : ℝ) : Isometry fun x : RFiltration L => x.aux30 c :=
  Isometry.of_dist_eq fun x y => dist_aux_eq_dist2 x y c

theorem continuous_average_rFiltration_imp : Continuous (average : RFiltration L → ℝ) := by
  have e : (average : RFiltration L → ℝ) = fun x => inner_ (const 1) x := funext fun x => by rw [inner__const_eq_mul, one_mul]
  rw [e]
  exact continuous_eq_gt_inner__one.comp (Continuous.prodMk_right _)

theorem zero_rFiltration_average_eq : (0 : RFiltration L).average2 = 0 := by rw [average2, zero_average_eq_zero, neg_zero, aux_zero_eq2]

theorem smul_average_eq_smul (t : ℝ≥0) (x : RFiltration L) : (t • x).average2 = t • x.average2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_ge_zero_smul, MetricCone.zero_ge_zero_smul, zero_rFiltration_average_eq]
  · ext a
    rw [average2, average2, aux_step_eq_step_sub, smul_step_step ht, smul_step_step ht, aux_step_eq_step_sub, smul_average_eq_mul]
    congr 1
    field_simp

end RFiltration
end CoreLib
