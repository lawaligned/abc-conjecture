module

public import Arithmetic.CoreLib.RFiltration.Joint

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
variable {L : Type*} [ValLattice L]

theorem le79 {a b : L} (h : a ≤ b) : val a ≤ val b := ModularVal.strict.monotone h
theorem zero_le28 (a : L) : 0 ≤ val a := ValLattice.val_bot (L := L) ▸ le79 bot_le
theorem le_totalOf2 (a : L) : val a ≤ totalOf L := le79 le_top

instance (x y : RFiltration L) : IsFiniteMeasure (joint x y) := (and_eq2 x y).choose_spec.1
instance (x : RFiltration L) : IsFiniteMeasure x.lawOn := by unfold lawOn; infer_instance
theorem joint_real_ici_eq_step (x y : RFiltration L) (a b : ℝ) : (joint x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (and_eq2 x y).choose_spec.2 a b

theorem tendsto_eq_gt_step_sub_atTop_totalOf (y : RFiltration L) : Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (totalOf L)) := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  obtain ⟨b, hb, lim⟩ := ModularVal.up _ mono ⟨totalOf L, by rintro _ ⟨n, rfl⟩; exact le_totalOf2 _⟩
  have top : b = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact (y.anti (by linarith)).trans (hb n)
  rwa [top] at lim

theorem tendsto_eq_gt_step_sub_atTop (S : L) (y : RFiltration L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have low : Tendsto (fun n : ℕ => val S + val (y.step (-n)) - totalOf L) atTop (𝓝 (val S)) := by
    simpa using ((tendsto_eq_gt_step_sub_atTop_totalOf y).const_add (val S)).sub_const (totalOf L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => le79 inf_le_left
  have := ModularVal.modular S (y.step (-n))
  have := le_totalOf2 (S ⊔ y.step (-n))
  dsimp only
  linarith

theorem eq91 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have gen : MeasurableSpace.generateFrom (range (Ici : ℝ → Set ℝ)) = Real.measurableSpace :=
    ((borel_eq_generateFrom_Ici ℝ).symm.trans BorelSpace.measurable_eq.symm)
  have cover : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  have span : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := ⟨fun n => Ici (-n), fun n => ⟨_, rfl⟩, cover⟩
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) (range Ici) (range Ici))
    (fun n => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) (generateFrom_eq_prod gen gen span span).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
    (fun n => measure_ne_top _ _) ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-p.1) (-p.2))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩ <;> simp only [mem_Ici] <;>
      linarith [le_max_left (-p.1) (-p.2), le_max_right (-p.1) (-p.2)]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)

theorem joint_eq (x y : RFiltration L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : joint x y = μ :=
  eq91 fun a b => by rw [joint_real_ici_eq_step, h]

theorem joint_eq_joint_map (x y : RFiltration L) : joint y x = (joint x y).map Prod.swap :=
  joint_eq _ _ fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici), preimage_swap_prod,
      joint_real_ici_eq_step, inf_comm]

private theorem tendsto_eq_gt_real2 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : ℕ → Set α} (hs : Monotone s) : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)

private theorem ici_sub_eq_univ : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩

private theorem monotone_eq_gt_ici : Monotone fun n : ℕ => Ici (-n : ℝ) :=
  fun _ _ h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem joint_real_ici_univ (x y : RFiltration L) (a : ℝ) : (joint x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have lim := tendsto_eq_gt_real2 (joint x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ h => prod_mono le_rfl (monotone_eq_gt_ici h)
  rw [← prod_iUnion, ici_sub_eq_univ] at lim
  simp only [joint_real_ici_eq_step] at lim
  exact tendsto_nhds_unique lim (tendsto_eq_gt_step_sub_atTop _ y)

theorem joint_real_univ_ici (x y : RFiltration L) (b : ℝ) : (joint x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [joint_eq_joint_map y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Ici),
    preimage_swap_prod, joint_real_ici_univ]

private theorem joint_map_real_ici (x y : RFiltration L) (a : ℝ) : ((joint x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, joint_real_ici_univ]

theorem real_ici_eq_step (x : RFiltration L) (a : ℝ) : x.lawOn.real (Ici a) = val (x.step a) := joint_map_real_ici x x a

theorem real_univ_eq_totalOf (x : RFiltration L) : x.lawOn.real univ = totalOf L := by
  have lim := tendsto_eq_gt_real2 x.lawOn monotone_eq_gt_ici
  rw [ici_sub_eq_univ] at lim
  simp only [real_ici_eq_step] at lim
  exact tendsto_nhds_unique lim (tendsto_eq_gt_step_sub_atTop_totalOf x)

theorem lawOn_eq (x : RFiltration L) {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (x.step a)) :
    x.lawOn = μ :=
  Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 (by rw [real_ici_eq_step, h])

theorem joint_map_eq_lawOn2 (x y : RFiltration L) : (joint x y).map Prod.fst = x.lawOn := (lawOn_eq x (joint_map_real_ici x y)).symm

theorem joint_map_eq_lawOn (x y : RFiltration L) : (joint x y).map Prod.snd = y.lawOn := by
  rw [joint_eq_joint_map y x, Measure.map_map measurable_snd measurable_swap]
  exact joint_map_eq_lawOn2 y x

theorem joint_real_univ_eq (x y : RFiltration L) : (joint x y).real univ = totalOf L := by
  rw [← real_univ_eq_totalOf x, ← joint_map_eq_lawOn2 x y, map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem real_iio_eq_totalOf (x : RFiltration L) (a : ℝ) : x.lawOn.real (Iio a) = totalOf L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, real_univ_eq_totalOf, real_ici_eq_step]

private theorem integral_ioi_zero_mul {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt ?_ hg.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem memLp2 {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
  simpa using h

theorem memLp_lawOn (x : RFiltration L) : MemLp (fun a : ℝ => a) 2 x.lawOn := by
  have m₁ : Measurable fun a : ℝ => max a 0 := by fun_prop
  have m₂ : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
  have pos : MemLp (fun a : ℝ => max a 0) 2 x.lawOn := by
    refine memLp2 m₁ ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      m₁.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_ioi_zero_mul x.integrableOnEqGtMulStep fun t ht => ?_)
    rw [← real_ici_eq_step]
    congr 2
    ext a
    simp [ht.not_ge]
  have neg : MemLp (fun a : ℝ => max (-a) 0) 2 x.lawOn := by
    refine memLp2 m₂ ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) m₂.aemeasurable two_pos]
    have int : IntegrableOn (fun t => -t * (totalOf L - val (x.step (-t)))) (Ioi 0) := by
      have h := x.integrableOnEqGtMulTotalOf
      rw [← neg_zero] at h
      exact h.comp_neg_Ioi
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integral_ioi_zero_mul int.neg fun t ht => ?_)
    rw [Pi.neg_apply, ← real_iio_eq_totalOf, neg_mul, neg_neg]
    congr 2
    ext a
    simp [ht.le.not_gt, lt_neg]
  convert pos.sub neg using 1
  ext a
  simp only [Pi.sub_apply]
  rcases le_total a 0 with h | h <;> simp [h]

theorem memLp_eq_gt_one (x y : RFiltration L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (joint x y) := by
  have := memLp_lawOn x
  rw [← joint_map_eq_lawOn2 x y] at this
  exact this.comp_of_map measurable_fst.aemeasurable

theorem memLp_eq_gt_joint (x y : RFiltration L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (joint x y) := by
  have := memLp_lawOn y
  rw [← joint_map_eq_lawOn x y] at this
  exact this.comp_of_map measurable_snd.aemeasurable

end RFiltration

end CoreLib
