module

public import Arithmetic.CoreLib.RFiltration.InnerIndicStepEqInnerIndicStep
public import Arithmetic.CoreLib.RFiltration.StepLeStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
open MetricCone ModularVal
variable {L : Type*} [ValLattice L]

private theorem eq_gt_step_sub (x : RFiltration L) : (fun a => val (x.step a) - if a ≤ 0 then totalOf L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then totalOf L else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

theorem integrable_eq_gt_step_sub_lt_zero (x : RFiltration L) : Integrable fun a => val (x.step a) - if a < 0 then totalOf L else 0 := by
  refine Integrable.congr ?_ (eq_gt_step_sub x)
  simpa only [top_inf_eq, totalOf] using integrable_eq_gt_step_sub_le_zero2 ⊤ x

theorem average_eq_integral_step (x : RFiltration L) : x.average = ∫ a, (val (x.step a) - if a < 0 then totalOf L else 0) := by
  rw [← integral_congr_ae (eq_gt_step_sub x)]
  simpa only [top_inf_eq, totalOf, indic_top_eq_const, inner__const_eq_mul, one_mul] using inner__indic_eq_integral_step_sub_le ⊤ x

theorem average_le_average {x y : RFiltration L} (h : ∀ a, x.step a ≤ y.step a) : x.average ≤ y.average := by
  rw [average_eq_integral_one_joint x y, average_eq_integral_joint x y]
  exact integral_mono_ae (integrable_eq_gt_one_joint x y) (integrable_eq_gt_joint x y) (one_le7 h)

theorem integrable_eq_gt_rel (x y : RFiltration L) : Integrable fun a => rel (x.step a) (y.step a) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => le79 (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step a) := fun a b h => le79 (inf_le_inf (x.anti h) (y.anti h))
  refine ((integrable_eq_gt_step_sub_lt_zero x).abs.add (integrable_eq_gt_step_sub_lt_zero y).abs).mono'
    (m₁.measurable.sub m₂.measurable).aestronglyMeasurable (.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_rel _ _), Pi.add_apply]
  split_ifs with h
  · have h₁ := rel_le_rel7 (le_top : x.step a ≤ ⊤) (y.step a)
    rw [rel, rel, top_inf_eq] at h₁
    have h₂ := neg_le_abs (val (y.step a) - totalOf L)
    rw [rel, totalOf] at *
    linarith [abs_nonneg (val (x.step a) - val (⊤ : L))]
  · rw [rel, sub_zero, sub_zero]
    linarith [le_abs_self (val (x.step a)), abs_nonneg (val (y.step a)), zero_le28 (x.step a ⊓ y.step a)]

theorem integral_rel_step_le (hm : totalOf L = 1) (x y : RFiltration L) : ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  have : IsProbabilityMeasure (joint x y) := isProbabilityMeasure_iff_real.2 (by rw [joint_real_univ_eq, hm])
  have mem : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (joint x y) := (memLp_eq_gt_one x y).sub (memLp_eq_gt_joint x y)
  have var := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => |p.1 - p.2|) (joint x y)
  rw [ProbabilityTheory.variance_eq_sub (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 _ from mem.abs)] at var
  simp only [Pi.pow_apply, sq_abs, ← dist_pow_eq_integral_pow] at var
  rw [← integral_max_one_sub]
  calc ∫ p, max (p.1 - p.2) 0 ∂joint x y ≤ ∫ p, |p.1 - p.2| ∂joint x y :=
        integral_mono (mem.integrable one_le_two).pos_part (mem.integrable one_le_two).abs
          fun p => max_le (le_abs_self _) (abs_nonneg _)
    _ ≤ dist x y := (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith) dist_nonneg)

theorem continuousAt_eq_gt_step (x : RFiltration L) {a : ℝ} (ha : x.lawOn {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  refine continuousAt_iff_continuous_left'_right'.2 ⟨tendsto_eq_gt_step_lt_step x a, ?_⟩
  have lim := tendsto_measure_biInter_gt (μ := x.lawOn) (a := a) (s := fun r => Icc a r)
    (fun _ _ => measurableSet_Icc.nullMeasurableSet) (fun i j _ h => Icc_subset_Icc_right h)
    ⟨a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > a, Icc a r = {a} := by
    ext s
    simp only [mem_iInter, mem_Icc, mem_singleton_iff]
    exact ⟨fun h => le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => (h b hb).2) (h (a + 1) (by simp)).1,
      fun h r hr => ⟨h.ge, h.le.trans hr.le⟩⟩
  rw [e, ha] at lim
  have lim' : Tendsto (fun r => val (x.step a) - x.lawOn.real (Icc a r)) (𝓝[>] a) (𝓝 (val (x.step a))) := by
    simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (val (x.step a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim' tendsto_const_nhds (.of_forall fun r => ?_) ?_
  · rw [← real_ici_eq_step, ← real_ici_eq_step, sub_le_iff_le_add]
    refine (measureReal_mono fun s hs => ?_).trans (measureReal_union_le _ _)
    exact (le_total r s).imp id fun h => ⟨hs, h⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr using le79 (x.anti (le_of_lt hr))

theorem tendsto_eq_gt_step_atTop_zero (y : RFiltration L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  have anti : Antitone fun n : ℕ => y.step n := fun m n h => y.anti (Nat.cast_le.2 h)
  obtain ⟨b, hb, lim⟩ := ModularVal.down _ anti ⟨0, by rintro _ ⟨n, rfl⟩; exact zero_le28 _⟩
  have bot : b = ⊥ := by
    refine le_bot_iff.1 (y.bot ▸ le_iInf fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge a
    exact (hb n).trans (y.anti hn)
  rwa [bot, ValLattice.val_bot] at lim

theorem antiAntitone_eq_gt_eq {L' : Type*} [ValLattice L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'} (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → RFiltration L) :
    AntiAntitoneStep fun a => f fun i => (y i).step a := by
  have anti : Antitone fun a => f fun i => (y i).step a := fun a b h => mono fun i => (y i).anti h
  have field91 : Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun a b h => le79 (anti h)
  have high : ∀ a, val (f fun i => (y i).step a) ≤ ∑ i, val ((y i).step a) := fun a => by
    simpa [bot, ValLattice.val_bot] using short (fun i => (y i).step a) ⊥ bot_le
  have low : ∀ a, totalOf L' - val (f fun i => (y i).step a) ≤ ∑ i, (totalOf L - val ((y i).step a)) := fun a => by
    simpa only [top, totalOf, Pi.top_apply] using short ⊤ (fun i => (y i).step a) le_top
  refine ⟨anti, fun a => eq179 (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    ValLattice.eq_top6 ?_, ValLattice.eq_bot6 ?_, ?_, ?_⟩
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_eq_gt_step_lt_step (y i) a).sub_const (val ((y i).step a))).const_add (val (f fun i => (y i).step a))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have h₁ := short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)
    have h₂ := le79 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => f fun i => (y i).step b) b hb)
    linarith
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_eq_gt_step_sub_atTop_totalOf (y i)).const_sub (totalOf L)).const_sub (totalOf L')
    simp only [sub_self, Finset.sum_const_zero, sub_zero] at lim
    refine le_of_tendsto' lim fun n => ?_
    linarith [low (-n), le79 (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · have lim := tendsto_finsetSum Finset.univ fun i _ => tendsto_eq_gt_step_atTop_zero (y i)
    rw [Finset.sum_const_zero] at lim
    exact ge_of_tendsto' lim fun n => (le79 (iInf_le (fun a => f fun i => (y i).step a) n)).trans (high n)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrableOnEqGtMulStep)
      (measurable_id.mul field91).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt ha) (zero_le28 _)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (high a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrableOnEqGtMulTotalOf).neg
      (measurable_id.mul (field91.const_sub _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha)
      (sub_nonneg.2 (le_totalOf2 _))), Pi.neg_apply, ← Finset.mul_sum]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (low a) (le_of_lt ha))

end RFiltration
end CoreLib
