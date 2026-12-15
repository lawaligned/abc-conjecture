module

public import Arithmetic.CoreLib.RFiltration.PushforwardSmulEqSmul
import Arithmetic.CoreLib.MetricCone.AddEqAndInner
import Arithmetic.CoreLib.NSAbsOneMem.IciEq
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
import Arithmetic.CoreLib.MeasurableIntIntegrable

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

structure MeasureFinIsFiniteMeasure (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [ValLattice L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  cellUnivEq : cell Set.univ = ⊤
  measurableSetImpMeasurableSet : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  measurableSetImpMeasurableSetImpCell : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  measurableSetImpCell : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] MeasureFinIsFiniteMeasure.fin
namespace MeasureFinIsFiniteMeasure
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [ValLattice L] (C : MeasureFinIsFiniteMeasure Ω L)
open MetricCone RFiltration
theorem cell_empty_eq_bot : C.cell ∅ = ⊥ := ValLattice.eq_bot6 (by rw [C.measurableSetImpCell _ .empty]; simp)
theorem le174 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  refine ModularVal.le161 (sub_nonpos.2 ?_)
  rw [← C.measurableSetImpMeasurableSet E F hE hF, C.measurableSetImpCell E hE, C.measurableSetImpCell _ (hE.inter hF)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hE using ⟨hE, hω hE⟩
private theorem cell_le_cell {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.le174 hE hF h.eventuallyLE
private theorem cell_eq_cell3 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E =ᵐ[C.ν] F) :
    C.cell E = C.cell F := (C.le174 hE hF h.le).antisymm (C.le174 hF hE h.symm.le)
private theorem totalOf_eq : totalOf L = C.ν.real Set.univ := by rw [totalOf, ← C.cellUnivEq, C.measurableSetImpCell _ .univ]
private theorem disjoint_cell {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.measurableSetImpMeasurableSet E F hE hF, h.inter_eq, C.cell_empty_eq_bot]
theorem isCompl_cell {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.disjoint_cell hE hE.compl disjoint_compl_right,
    by rw [codisjoint_iff, ← C.measurableSetImpMeasurableSetImpCell _ _ hE hE.compl, Set.union_compl_self, C.cellUnivEq]⟩
theorem cell_eq_iSup_cell2 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have field91 : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, C.cell (Set.accumulate E n) ≤ ⨆ n, C.cell (E n) := fun n => by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.accumulate_succ, C.measurableSetImpMeasurableSetImpCell _ _ (field91 n) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (ModularVal.eq179 (iSup_le fun n => C.cell_le_cell (hE n) (.iUnion hE) (Set.subset_iUnion E n))
    ?_).symm
  rw [C.measurableSetImpCell _ (.iUnion hE)]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate)
    fun n => ?_
  exact (C.measurableSetImpCell _ (field91 n)).ge.trans (ModularVal.le79 (finite n))
theorem cell_eq_iInf_cell {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have field91 : ∀ n, MeasurableSet (Set.dissipate E n) := fun n => .biInter (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E n) := fun n => by
    induction n with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.dissipate_succ, C.measurableSetImpMeasurableSet _ _ (field91 n) (hE _)]
      exact le_inf ih (iInf_le (fun n => C.cell (E n)) _)
  refine ModularVal.eq179 (le_iInf fun n => C.cell_le_cell (.iInter hE) (hE n) (Set.iInter_subset E n)) ?_
  rw [C.measurableSetImpCell _ (.iInter hE), ← Set.iInter_dissipate]
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (field91 n).nullMeasurableSet) Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)) fun n => ?_
  exact (ModularVal.le79 (finite n)).trans (C.measurableSetImpCell _ (field91 n)).le
private theorem antiAntitone_eq_gt_cell {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    AntiAntitoneStep fun a => C.cell {ω | a ≤ g ω} := by
  refine NSAbsOneMem.antiAntitone5 (fun a b hab => C.cell_le_cell (hg measurableSet_Ici) (hg measurableSet_Ici)
    fun ω hω => hab.trans hω) (C.ν.map g) ?_ (fun a => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  · rw [map_measureReal_apply hg measurableSet_Ici]
    exact C.measurableSetImpCell _ (hg measurableSet_Ici)
  · rw [map_measureReal_apply hg .univ]
    exact C.totalOf_eq
theorem antiAntitone_eq_gt_abs_le (f : Lp ℝ 2 C.ν) :
    AntiAntitoneStep fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.antiAntitone_eq_gt_cell (Lp.aestronglyMeasurable f).measurable_mk
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
def fn162 (f : Lp ℝ 2 C.ν) : RFiltration L := RFiltration.ofData (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.antiAntitone_eq_gt_abs_le f)
theorem step_eq_cell_abs (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.fn162 f).step a = C.cell {ω | a ≤ g ω} := by
  refine C.cell_eq_cell3 ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici) (hg measurableSet_Ici) ?_
  filter_upwards [h, (Lp.aestronglyMeasurable f).ae_eq_mk] with ω h₁ h₂
  exact congrArg (a ≤ ·) (h₂.symm.trans h₁)
private theorem heightFn {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} := hg measurableSet_Ici
private theorem eq103 (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).measurable_mk, (Lp.aestronglyMeasurable f).ae_eq_mk⟩
private theorem aEMeasurable_eq_gt (f g : Lp ℝ 2 C.ν) : AEMeasurable (fun ω => (f ω, g ω)) C.ν :=
  (Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable
theorem joint_eq_map_eq_gt2 (f g : Lp ℝ 2 C.ν) : joint (C.fn162 f) (C.fn162 g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf, h6⟩ := C.eq103 f
  obtain ⟨g', hg, eg⟩ := C.eq103 g
  rw [Measure.map_congr (h6.prodMk eg)]
  refine joint_eq _ _ fun a b => ?_
  rw [map_measureReal_apply (hf.prodMk hg) (measurableSet_Ici.prod measurableSet_Ici), C.step_eq_cell_abs f hf h6,
    C.step_eq_cell_abs g hg eg, ← C.measurableSetImpMeasurableSet _ _ (heightFn hf a) (heightFn hg b), C.measurableSetImpCell _ ((heightFn hf a).inter (heightFn hg b))]
  rfl
theorem lawOn_eq_map (f : Lp ℝ 2 C.ν) : (C.fn162 f).lawOn = C.ν.map f := by
  rw [lawOn, joint_eq_map_eq_gt2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (C.aEMeasurable_eq_gt f f)]
  rfl
theorem isometry2 : Isometry C.fn162 := by
  refine .of_dist_eq fun f g => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_pow_eq_integral_pow, joint_eq_map_eq_gt2, integral_map (C.aEMeasurable_eq_gt f g) (by fun_prop), dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
theorem zero_zero2 : C.fn162 0 = 0 := by
  ext a
  rw [C.step_eq_cell_abs 0 measurable_zero (Lp.coeFn_zero ..), zero_rFiltration_step_zero]
  split_ifs with h <;> simp [h, C.cellUnivEq, C.cell_empty_eq_bot]
private theorem add_eq_and_inner__eq_inner_and (f g : Lp ℝ 2 C.ν) : C.fn162 (f + g) = C.fn162 f ⊞₂ C.fn162 g ∧
    inner_ (C.fn162 f) (C.fn162 g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.fn162 ((a : ℝ) • f) = a • C.fn162 f :=
  add_eq_and_inner_ (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isometry2.dist_eq v w) C.zero_zero2 trivial trivial
theorem add_eq18 (f g : Lp ℝ 2 C.ν) : C.fn162 (f + g) = C.fn162 f ⊞₂ C.fn162 g := (C.add_eq_and_inner__eq_inner_and f g).1
theorem smul_eq_smul34 (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.fn162 ((c : ℝ) • f) = c • C.fn162 f := (C.add_eq_and_inner__eq_inner_and f f).2.2 c
theorem inner__eq_inner (f g : Lp ℝ 2 C.ν) : inner_ (C.fn162 f) (C.fn162 g) = inner ℝ f g := (C.add_eq_and_inner__eq_inner_and f g).2.1
theorem opposite_sub (f : Lp ℝ 2 C.ν) : RFiltration.Opposite (C.fn162 f) (C.fn162 (-f)) := by
  rw [RFiltration.Opposite, ← add_eq18, add_neg_cancel, zero_zero2]
theorem pred_sub2 (f g : Lp ℝ 2 C.ν) : Pred64 (C.fn162 f) (C.fn162 (-f)) (C.fn162 g) :=
  ((C.opposite_sub f).eq_pred_iff _).2 (by rw [inner__eq_inner, inner__eq_inner, inner_neg_right, add_neg_cancel])
def Pred37 (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem pred_cell {E : Set Ω} (hE : MeasurableSet E) : C.Pred37 (C.cell E) := fun F hF => by
  rw [← C.measurableSetImpMeasurableSet E F hE hF, ← C.measurableSetImpMeasurableSet E _ hE hF.compl, ← C.measurableSetImpMeasurableSetImpCell _ _ (hE.inter hF) (hE.inter hF.compl),
    Set.inter_union_compl]
private theorem eq_iff_le_add (S : L) {E : Set Ω} (hE : MeasurableSet E) :
    S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ ↔ val S ≤ val (S ⊓ C.cell E) + val (S ⊓ C.cell Eᶜ) :=
  NSAbsOneMem.eq_iff_le_add (C.isCompl_cell hE).disjoint S
private theorem cell_le_cell_inter {S : L} {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : S = S ⊓ C.cell F ⊔ S ⊓ C.cell Fᶜ) :
    val (S ⊓ C.cell E) ≤ val (S ⊓ C.cell (E ∩ F)) + val (S ⊓ C.cell (E ∩ Fᶜ)) := by
  rw [C.measurableSetImpMeasurableSet E F hE hF, C.measurableSetImpMeasurableSet E _ hE hF.compl, ← inf_assoc, ← inf_assoc, ← C.eq_iff_le_add _ hF]
  exact NSAbsOneMem.eq473 (C.isCompl_cell hF).disjoint h (C.pred_cell hE F hF)
private theorem cell_add_cell_le (S : L) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : val (S ⊓ C.cell E) + val (S ⊓ C.cell F) ≤ val (S ⊓ C.cell (E ∪ F)) := by
  rw [C.measurableSetImpMeasurableSetImpCell E F hE hF]
  exact NSAbsOneMem.add_le6 (C.disjoint_cell hE hF h) S
private theorem real_eq_cell {S : L} (h : C.Pred37 S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  have le : ∀ E, MeasurableSet E → val (S ⊓ C.cell E) ≤ C.ν.real E :=
    fun E hE => (ModularVal.le79 inf_le_right).trans (C.measurableSetImpCell E hE).le
  obtain ⟨μ, _, hμ⟩ := real_eq C.ν (fun E => val (S ⊓ C.cell E)) (fun _ _ => ValLattice.zero_le28 _) le
    fun E F hE hF field101 => by
      refine le_antisymm ?_ (C.cell_add_cell_le S hE hF field101)
      have := C.cell_le_cell_inter (hE.union hF) hE (h E hE)
      rwa [Set.union_inter_cancel_left, ← Set.sdiff_eq, Set.union_sdiff_cancel_left field101.le_bot] at this
  refine ⟨μ, Measure.le_iff.2 fun E hE => ?_, hμ⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hμ E hE).le.trans (le E hE))
private theorem inner__indic_eq_integral {S : L} {μ : Measure Ω} (le : μ ≤ C.ν)
    (hμ : ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E)) (f : Lp ℝ 2 C.ν) :
    inner_ (indic S) (C.fn162 f) = ∫ ω, f ω ∂μ := by
  have := isFiniteMeasure_of_le C.ν le
  obtain ⟨g, hg, e⟩ := C.eq103 f
  have law : (eq52 ⊥ S (C.fn162 f)).lawOn = μ.map g := lawOn_eq _ fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, ValLattice.eq_one_sub, step_one_eq_step, ValLattice.val_bot, sub_zero, sup_bot_eq,
      C.step_eq_cell_abs f hg e, inf_comm]
    exact hμ _ (heightFn hg a)
  have mean := average_eq_inner__indic_sub_inner__indic ⊥ S (C.fn162 f)
  rw [indic_bot_eq_zero, inner__zero_eq_zero4, sub_zero, RFiltration.average, law, integral_map hg.aemeasurable (by fun_prop)] at mean
  rw [← mean]
  exact integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_eq e).symm
theorem pred_iff2 (S : L) : C.Pred37 S ↔ ∀ f, RFiltration.Pred37 (C.fn162 f) (C.fn162 (-f)) S := by
  refine ⟨fun h f => ?_, fun h E hE => ?_⟩
  · obtain ⟨μ, le, hμ⟩ := C.real_eq_cell h
    rw [RFiltration.Pred37, C.inner__indic_eq_integral le hμ, C.inner__indic_eq_integral le hμ,
      integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_le (Lp.coeFn_neg f))]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  · let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top _ _) 1
    have field91 : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have h6 : f =ᵐ[C.ν] E.indicator fun _ => 1 := indicatorConstLp_coeFn
    have atom : (C.fn162 f).lawOn {1 / 2} = 0 := by
      rw [lawOn_eq_map, Measure.map_congr h6, Measure.map_apply field91 (measurableSet_singleton _)]
      refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
      by_cases h : ω ∈ E <;> norm_num [h] at hω
    have cut := ((C.opposite_sub f).pred_iff2 S).1 (h f) _ atom
    rw [C.step_eq_cell_abs f field91 h6, C.step_eq_cell_abs (-f) field91.neg ((Lp.coeFn_neg f).trans h6.neg)] at cut
    convert cut using 4 <;> ext ω <;> by_cases h : ω ∈ E <;> norm_num [h]
private theorem pred_step {z : RFiltration L} (h : ∀ a, C.Pred37 (z.step a)) (f : Lp ℝ 2 C.ν) (a : ℝ) :
    C.Pred37 ((z ⊞₂ C.fn162 f).step a) :=
  (C.pred_iff2 _).2 fun k =>
    (C.opposite_sub k).pred83 (fun b => (C.pred_iff2 _).1 (h b) k) (C.pred_sub2 k f) a
section Pred58
variable {z : RFiltration L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h8 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h8 hg eg
private theorem lawOn_eq_map_eq_gt_one : (z ⊞₂ C.fn162 g).lawOn = μ.map fun p => p.2 + g' p.1 := by
  have pair : joint z (C.fn162 g) = μ.map fun p => (p.2, g' p.1) := joint_eq _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.step_eq_cell_abs g hg eg, inf_comm,
      ← h8 _ _ (heightFn hg b)]
    exact congrArg _ (Set.ext fun p => and_comm)
  rw [lawOn_eq_joint_map, pair, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
private theorem real_abs_one_mem (h : ∀ a, C.Pred37 (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.fn162 g).step b) := by
  have below : ∀ δ > 0, μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.fn162 g).step (b - δ)) := by
    intro δ hδ
    obtain ⟨m, le, hm⟩ := C.real_eq_cell (C.pred_step h g (b - δ))
    have := isFiniteMeasure_of_le C.ν le
    have sumMemEqGtOne := NSAbsOneMem.abs_one_mem_and (μ := μ) (ν := m) hg (b := b - δ) hδ (fun s F hF hs => ?_) hE
    · rw [sub_add_cancel] at sumMemEqGtOne
      rw [inf_comm, ← hm E hE]
      exact ENNReal.toReal_mono (measure_ne_top _ _) sumMemEqGtOne
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((h8 F _ hF).le.trans ?_)
    refine le_trans (ModularVal.le79 (le_inf ?_ inf_le_left)) (hm F hF).ge
    have add := step_le_step_add z (C.fn162 g) (b - δ - s) s
    rw [sub_add_cancel, C.step_eq_cell_abs g hg eg] at add
    exact (le_inf inf_le_right (inf_le_left.trans (C.cell_le_cell hF (heightFn hg s) hs))).trans add
  have lim := ((NSAbsOneMem.tendsto_eq_gt_real (ρ := (z ⊞₂ C.fn162 g).lawOn) b).sub_const
    (val ((z ⊞₂ C.fn162 g).step b))).const_add (val (C.cell E ⊓ (z ⊞₂ C.fn162 g).step b))
  simp only [real_ici_eq_step, sub_self, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have pos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  linarith [below _ pos, ModularVal.sub_le_sub4 (C.cell E) ((z ⊞₂ C.fn162 g).anti (sub_le_self b pos.le))]
private theorem real_abs_one_mem_and_le_add (h : ∀ a, C.Pred37 (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.fn162 g).step b) := by
  have sum : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have inside := C.real_abs_one_mem h8 g hg eg h hE b
  have absNodeEq := C.real_abs_one_mem h8 g hg eg h hE.compl b
  have parts := (NSAbsOneMem.add_le6 (C.isCompl_cell hE).disjoint ((z ⊞₂ C.fn162 g).step b)).trans
    (ModularVal.le79 inf_le_left)
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {p | b ≤ p.2 + g' p.1}) (measurable_fst hE)
  rw [← real_ici_eq_step, C.lawOn_eq_map_eq_gt_one h8 g hg eg, map_measureReal_apply sum measurableSet_Ici, inf_comm _ (C.cell E),
    inf_comm _ (C.cell Eᶜ)] at parts
  rw [Set.sdiff_eq, Set.inter_comm, Set.inter_comm _ (_ᶜ)] at split
  exact le_antisymm inside (le_of_add_le_add_right (parts.trans (split.ge.trans (add_le_add le_rfl absNodeEq))))
end Pred58
theorem isFiniteMeasure_and_map_eq {z : RFiltration L} (h : ∀ a, C.Pred37 (z.step a)) : ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.lawOn ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, joint (C.fn162 f) (z ⊞₂ C.fn162 g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m le hm using fun a => C.real_eq_cell (h a)
  have := fun a => isFiniteMeasure_of_le C.ν (le a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hm b E hE).le.trans ((ModularVal.le79 (inf_le_inf_right _ (z.anti hab))).trans (hm a E hE).ge))
  obtain ⟨μ, fst, hμ⟩ := NSAbsOneMem.ici_eq le anti (ρ := z.lawOn)
    (fun a => by rw [hm a _ .univ, C.cellUnivEq, inf_top_eq, real_ici_eq_step]) (by rw [real_univ_eq_totalOf, C.totalOf_eq])
  have fin : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, fst]
    exact measure_lt_top _ _⟩
  have h8 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) := fun E a hE => by
    rw [Measure.real, hμ E a hE, inf_comm]
    exact hm a E hE
  refine ⟨μ, fin, fst, (lawOn_eq z fun a => ?_).symm, h8, fun f g => ?_⟩
  · rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod, h8 _ _ .univ, C.cellUnivEq,
      top_inf_eq]
  obtain ⟨f', hf, h6⟩ := C.eq103 f
  obtain ⟨g', hg, eg⟩ := C.eq103 g
  have e : (fun p : Ω × ℝ => (f p.1, p.2 + g p.1)) =ᵐ[μ] fun p => (f' p.1, p.2 + g' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, f ω = f' ω ∧ g ω = g' ω by rw [fst]; exact h6.and eg)] with p hp
    rw [hp.1, hp.2]
  rw [Measure.map_congr e]
  refine joint_eq _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.step_eq_cell_abs f hf h6]
  exact C.real_abs_one_mem_and_le_add h8 g hg eg h (heightFn hf a) b
theorem eq_add_and_pred {z : RFiltration L} (h : ∀ a, C.Pred37 (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.fn162 f ⊞₂ C.fn162 g = z ⊞₂ C.fn162 (f + g) ∧ ∀ a, C.Pred37 ((z ⊞₂ C.fn162 f).step a) :=
  ⟨by rw [(C.opposite_sub g).eq463 (fun a => (C.pred_iff2 _).1 (h a) g) (C.pred_sub2 g f), add_eq18],
    C.pred_step h f⟩
def eq30 {L' : Type*} [ValLattice L'] (φ : BoundedLatticeHom L L') (fn94 : ∀ a, val (φ a) = val a) : MeasureFinIsFiniteMeasure Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  cellUnivEq := by rw [C.cellUnivEq]; exact φ.map_top'
  measurableSetImpMeasurableSet E F hE hF := by rw [C.measurableSetImpMeasurableSet E F hE hF]; exact φ.map_inf' _ _
  measurableSetImpMeasurableSetImpCell E F hE hF := by rw [C.measurableSetImpMeasurableSetImpCell E F hE hF]; exact φ.map_sup' _ _
  measurableSetImpCell E hE := by rw [fn94, C.measurableSetImpCell E hE]
def pullback {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : MeasureFinIsFiniteMeasure Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  cellUnivEq := C.cellUnivEq
  measurableSetImpMeasurableSet E F hE hF := C.measurableSetImpMeasurableSet _ _ (hπ hE) (hπ hF)
  measurableSetImpMeasurableSetImpCell E F hE hF := C.measurableSetImpMeasurableSetImpCell _ _ (hπ hE) (hπ hF)
  measurableSetImpCell E hE := by rw [C.measurableSetImpCell _ (hπ hE), map_measureReal_apply hπ hE]
end MeasureFinIsFiniteMeasure

end CoreLib
