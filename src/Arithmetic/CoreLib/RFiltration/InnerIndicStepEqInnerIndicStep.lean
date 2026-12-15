module

public import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
open MetricCone
variable {L : Type*} [ValLattice L]

private def zero3 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem zero_eq_zero11 (s : ℝ) : zero3 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [zero3, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem abs_zero_abs_eq_ioc_zero_indicator (s a : ℝ) : |zero3 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [zero3, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_ioc_indicator_one_imp (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_ioc_indicator_one_imp_eq_max (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_zero2 (s : ℝ) : Integrable (zero3 s) := by
  rw [zero_eq_zero11]; exact (integrable_ioc_indicator_one_imp _ _).sub (integrable_ioc_indicator_one_imp _ _)

private theorem integral_zero_eq (s : ℝ) : ∫ a, zero3 s a = s := by
  rw [zero_eq_zero11, integral_sub (integrable_ioc_indicator_one_imp _ _) (integrable_ioc_indicator_one_imp _ _), integral_ioc_indicator_one_imp_eq_max, integral_ioc_indicator_one_imp_eq_max, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_zero_abs_eq_abs (s : ℝ) : ∫ a, |zero3 s a| = |s| := by
  simp only [abs_zero_abs_eq_ioc_zero_indicator]
  rw [integral_add (integrable_ioc_indicator_one_imp _ _) (integrable_ioc_indicator_one_imp _ _), integral_ioc_indicator_one_imp_eq_max, integral_ioc_indicator_one_imp_eq_max, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_eq_gt_zero_one_mul_one (x y : RFiltration L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => zero3 q.1.1 q.2 * q.1.2) ((joint x y).prod volume) := by
  have field91 : Measurable fun q : (ℝ × ℝ) × ℝ => zero3 q.1.1 q.2 * q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff field91.aestronglyMeasurable).2 ⟨.of_forall fun p => (integrable_zero2 p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, integral_abs_zero_abs_eq_abs]
  simpa only [abs_mul] using (integrable_eq_gt_one_mul_joint x y).abs

private theorem sub_le_zero2 (x y : RFiltration L) (a : ℝ) :
    inner_ (indic (x.step a)) y - (if a ≤ 0 then y.average else 0) = ∫ p, zero3 p.1 a * p.2 ∂joint x y := by
  have int : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (joint x y) :=
    ((integrable_eq_gt_joint x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [inner__indic_step_eq_integral_le_one, average_eq_integral_joint x y]
  split_ifs with h
  · rw [← integral_sub int (integrable_eq_gt_joint x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [zero3, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [zero3, h])

theorem integrable_eq_gt3 (x y : RFiltration L) :
    Integrable fun a => inner_ (indic (x.step a)) y - if a ≤ 0 then y.average else 0 := by
  simp only [sub_le_zero2]
  exact (integrable_eq_gt_zero_one_mul_one x y).integral_prod_right

theorem inner__eq_inner__indic_step_sub (x y : RFiltration L) : inner_ x y = ∫ a, (inner_ (indic (x.step a)) y - if a ≤ 0 then y.average else 0) := by
  simp only [sub_le_zero2]
  rw [← integral_integral_swap (integrable_eq_gt_zero_one_mul_one x y), inner__eq]
  simp only [integral_mul_const, integral_zero_eq]

theorem integrable_eq_gt_step_sub_le_zero2 (S : L) (x : RFiltration L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [inner__indic_eq, indic_average_eq, inf_comm S] using integrable_eq_gt3 x (indic S)

theorem inner__indic_eq_integral_step_sub_le (S : L) (x : RFiltration L) :
    inner_ (indic S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  simpa only [inner__indic_eq, indic_average_eq, inf_comm S, inner__eq_inner_ x] using inner__eq_inner__indic_step_sub x (indic S)

theorem dist_indic_pow_eq_spread (S T : L) : dist (indic S) (indic T) ^ 2 = ModularVal.spread S T := by
  rw [dist_pow_eq_pow_add, nrm_indic_pow_eq, nrm_indic_pow_eq, inner__indic_eq, ModularVal.spread_eq_add_sub]

theorem tendsto_eq_gt_step_lt_step (x : RFiltration L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.lawOn) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg : Tendsto (fun b : ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← real_ici_eq_step, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg

theorem tendsto_eq_gt_indic_step_lt_indic (x : RFiltration L) (a : ℝ) :
    Tendsto (fun b => indic (x.step b)) (𝓝[<] a) (𝓝 (indic (x.step a))) := by
  have lim : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_eq_gt_step_lt_step x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← ModularVal.spread_eq_sub (x.anti (le_of_lt hb)), ModularVal.spread_eq_spread2, ← dist_indic_pow_eq_spread, Real.sqrt_sq dist_nonneg]

private theorem eq_zero22 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ} (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) :
    f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! x2
  have := measure_mono_null (s := Ioo l a) (fun b hb => x2 b hb) ae
  simp [hl.not_ge] at this

theorem inner__indic_step_eq_inner__indic_step {V y z : RFiltration L} (h : inner_ V (y ⊞₂ z) = inner_ V y + inner_ V z) (a : ℝ) :
    inner_ (indic (V.step a)) (y ⊞₂ z) = inner_ (indic (V.step a)) y + inner_ (indic (V.step a)) z := by
  obtain ⟨finPowDefEq, h6⟩ : ∃ finPowDefEq : RFiltration L → ℝ → ℝ,
      ∀ w b, finPowDefEq w b = inner_ (indic (V.step b)) w - if b ≤ 0 then w.average else 0 := ⟨_, fun _ _ => rfl⟩
  have int : ∀ w, Integrable (finPowDefEq w) := fun w => funext (h6 w) ▸ integrable_eq_gt3 V w
  have eq : ∀ w, ∫ b, finPowDefEq w b = inner_ V w := fun w => by simp only [h6, ← inner__eq_inner__indic_step_sub]
  have split : ∀ b, finPowDefEq (y ⊞₂ z) b - (finPowDefEq y b + finPowDefEq z b) =
      inner_ (indic (V.step b)) (y ⊞₂ z) - (inner_ (indic (V.step b)) y + inner_ (indic (V.step b)) z) := fun b => by
    simp only [h6, average_eq_average_add_average]
    split_ifs <;> ring
  have integralIn : Integrable fun b => finPowDefEq y b + finPowDefEq z b := (int y).add (int z)
  have zero : ∫ b, (finPowDefEq (y ⊞₂ z) b - (finPowDefEq y b + finPowDefEq z b)) = 0 := by
    rw [integral_sub (int _) integralIn, integral_add (int y) (int z), eq, eq, eq, h, sub_self]
  have h8 : Integrable fun b => finPowDefEq (y ⊞₂ z) b - (finPowDefEq y b + finPowDefEq z b) := (int _).sub integralIn
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun b => (sub_nonneg.2 (inner__add_inner__inner_ _ y z)).trans_eq (split b).symm) h8).1 zero
  have cont : ∀ w : RFiltration L, Tendsto (fun b => inner_ (indic (V.step b)) w) (𝓝[<] a) (𝓝 (inner_ (indic (V.step a)) w)) :=
    fun w => ((continuous_eq_gt_inner__one.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_eq_gt_indic_step_lt_indic V a)
  simp only [split] at ae
  exact sub_eq_zero.1 (eq_zero22 ae ((cont _).sub ((cont y).add (cont z))))

end RFiltration
end CoreLib
