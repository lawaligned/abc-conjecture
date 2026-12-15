module

public import Arithmetic.CoreLib.RFiltration.StepLeStep
public import Arithmetic.CoreLib.RFiltration.InnerIndicStepEqInnerIndicStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
open MetricCone
variable {L : Type*} [ValLattice L]

theorem step_le_step_add (x y : RFiltration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [step_eq_step7]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem eq388 {x y : RFiltration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.average ≤ x.average) : x = y := by
  ext a
  exact ModularVal.eq179 (h a) (by rw [← real_ici_eq_step, ← real_ici_eq_step, lawOn_eq_lawOn h hm])

theorem eq259 {x y z : RFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.average ≤ x.average + y.average) : x ⊞₂ y = z :=
  eq388 (step_le_step3 h) (by rwa [average_eq_average_add_average])

theorem eq154 {x y z : RFiltration L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤ s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine eq259 (fun s t => ?_) (by simp only [average_eq_average_add_average, add_assoc, le_refl])
  rw [(x ⊞₂ (y ⊞₂ z)).left]
  refine le_iInf₂ fun c hc => ?_
  have h₁ : (x ⊞₂ y).step s ≤ ⨆ u : Finset ℝ, u.sup fun a => x.step a ⊓ y.step (c - t - a) := by
    rw [step_eq_step7]
    refine iInf₂_le_of_le (c - t) (by simpa [sub_lt_iff_lt_add] using hc) (iSup_le fun a => ?_)
    exact le_iSup_of_le {a} (by simp)
  refine (inf_le_inf_right _ h₁).trans ?_
  rw [inf_comm, ValLattice.iSup_eq_iSup3 (Monotone.directed_le fun u u' h => Finset.sup_mono h)]
  refine iSup_le fun u => ?_
  rw [inf_comm]
  refine (hd u _ t).trans (Finset.sup_le fun a _ => ?_)
  have h₂ := step_le_step_add y z (c - t - a) t
  have h₃ := step_le_step_add x (y ⊞₂ z) a (c - t - a + t)
  rw [show a + (c - t - a + t) = c by ring] at h₃
  rw [inf_assoc]
  exact (inf_le_inf_left _ h₂).trans h₃

theorem tendsto_eq_gt_step4 (y : RFiltration L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  have := ValLattice.tendsto_eq_gt_atTop_iInf y.anti
  rwa [y.bot, ValLattice.val_bot] at this

theorem antiAntitone3 {L' J : Type*} [ValLattice L'] [Fintype J] (y : J → RFiltration L') {s : ℝ → L} (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, totalOf L - val (s a) ≤ ∑ j, (totalOf L' - val ((y j).step a))) : AntiAntitoneStep s := by
  have fn94 : Antitone fun a => val (s a) := fun a b h => le79 (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine ModularVal.eq179 (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have lim : Tendsto (fun b => val (s a) + ∑ j, (val ((y j).step b) - val ((y j).step a))) (𝓝[<] a)
        (𝓝 (val (s a))) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_eq_gt_step_lt_step (y j) a).sub_const (val ((y j).step a))).const_add (val (s a))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := le79 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb)
    linarith [inc b a (le_of_lt hb)]
  · refine ValLattice.eq_top6 ?_
    have lim : Tendsto (fun n : ℕ => totalOf L - ∑ j, (totalOf L' - val ((y j).step (-n)))) atTop (𝓝 (totalOf L)) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_eq_gt_step_sub_atTop_totalOf (y j)).const_sub (totalOf L')).const_sub (totalOf L)
    refine le_of_tendsto' lim fun n => ?_
    have := le79 (le_iSup s (-n))
    linarith [lo (-n)]
  · refine ValLattice.eq_bot6 ?_
    have lim : Tendsto (fun a => ∑ j, val ((y j).step a)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => tendsto_eq_gt_step4 (y j)
    exact ge_of_tendsto' lim fun a => (le79 (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrableOnEqGtMulStep)
      (measurable_id.mul fn94.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [← Finset.mul_sum, Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (zero_le28 _))]
    exact mul_le_mul_of_nonneg_left (hi a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrableOnEqGtMulTotalOf).neg
      (measurable_id.mul (measurable_const.sub fn94.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Pi.neg_apply, ← Finset.mul_sum,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (le_totalOf2 _)))]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (lo a) (le_of_lt ha))

theorem average_eq_integral_step_sub_le_zero (x : RFiltration L) : x.average = ∫ a, (val (x.step a) - if a ≤ 0 then totalOf L else 0) := by
  simpa [indic_top_eq_const, inner__const_eq_mul, totalOf] using inner__indic_eq_integral_step_sub_le ⊤ x

theorem abs_average_abs_le_nrm (hm : totalOf L = 1) (x : RFiltration L) : |x.average| ≤ nrm x := by
  have h := abs_inner__abs_le_nrm_mul_nrm (indic (⊤ : L)) x
  have h₁ : nrm (indic (⊤ : L)) = 1 :=
    (sq_eq_sq₀ (zero_le_nrm _) zero_le_one).1 (by rw [nrm_indic_pow_eq, one_pow]; exact hm)
  rwa [h₁, indic_top_eq_const, inner__const_eq_mul, one_mul, one_mul] at h

end RFiltration
end CoreLib
