module

public import Arithmetic.CoreLib.ModP.StepSubEq
public import Arithmetic.CoreLib.RFiltration.InnerConstEqMul
public import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone RFiltration

namespace StepSubEq
variable {L : Type*} [ValLattice L] {x y : RFiltration L} {R R' : ℝ}

theorem aux479 (h : StepSubEq x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := top_le_iff.1 (h.1 ▸ x.anti ha)

theorem fn51 (h : StepSubEq x R) (hR : R ≤ R') : StepSubEq x R' :=
  ⟨h.aux479 (neg_le_neg hR), fun a ha => h.2 a (hR.trans_lt ha)⟩

theorem zero_le29 (h : StepSubEq x R) (hm : totalOf L = 1) : 0 ≤ R := by
  by_contra! hR
  have h₁ : (⊤ : L) = ⊥ := h.1.symm.trans (h.2 (-R) (by linarith))
  rw [totalOf, h₁, ValLattice.val_bot] at hm
  exact zero_ne_one hm

theorem aux11 (A : ℝ≥0) (x : RFiltration L) : StepSubEq (x.aux11 A) A :=
  ⟨by simp [aux_step_eq_le], fun a ha => by
    have : ¬ a ≤ -(A : ℝ) := by linarith [A.coe_nonneg]
    simp [aux_step_eq_le, this, ha.not_ge]⟩

theorem stepSub_mul (hx : StepSubEq x R) (hy : StepSubEq y R) : StepSubEq (x ⊞₂ y) (2 * R) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [step_eq_step7, eq_top_iff]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-R) ?_
    rw [hx.1, hy.aux479 (by linarith [mem_Iio.1 hc']), inf_idem]
  · obtain ⟨c', h₁, h₂⟩ := exists_between hc
    rw [step_eq_step7, eq_bot_iff]
    refine iInf₂_le_of_le c' h₂ (iSup_le fun a => ?_)
    rcases lt_or_ge R a with h | h
    · rw [hx.2 a h, bot_inf_eq]
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]

private theorem le_zero_add_mul {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  rw [zero_add, sub_zero, mul_comm, ← div_le_iff₀ hδ]
  exact Int.le_ceil _

theorem _root_.CoreLib.ModP.aux_zero_step_le_step {δ : ℝ} (hδ : 0 < δ) (x : RFiltration L) (a : ℝ) :
    (x.aux26 δ 0 hδ).step a ≤ x.step a := x.anti (le_zero_add_mul hδ a)

theorem aux26 (h : StepSubEq x R) {δ : ℝ} (hδ : 0 < δ) : StepSubEq (x.aux26 δ 0 hδ) (R + δ) := by
  refine ⟨h.aux479 ?_, fun a ha => le_bot_iff.1 ((aux_zero_step_le_step hδ x a).trans (h.2 a (by linarith)).le)⟩
  have h₁ := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((-(R + δ) - 0) / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h₁
  linarith

theorem range_aux_zero_step_finite (h : StepSubEq x R) {δ : ℝ} (hδ : 0 < δ) : (range (x.aux26 δ 0 hδ).step).Finite := by
  refine ((((finite_Icc ⌈-R / δ⌉ ⌊R / δ⌋).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [aux_step_eq_step_add_mul_sub]
  generalize ⌈(a - 0) / δ⌉ = k
  rcases lt_or_ge k ⌈-R / δ⌉ with h₁ | h₁
  · rw [Int.lt_ceil, lt_div_iff₀ hδ] at h₁
    exact .inr (.inl (h.aux479 (by linarith)))
  rcases lt_or_ge ⌊R / δ⌋ k with h₂ | h₂
  · rw [Int.floor_lt, div_lt_iff₀ hδ] at h₂
    exact .inl (h.2 _ (by linarith))
  exact .inr (.inr ⟨k, ⟨h₁, h₂⟩, rfl⟩)

theorem inner__indic_eq2 (h : StepSubEq x R) (hR : 0 ≤ R) (S : L) :
    inner_ x (indic S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  simp only [inner__eq_sub_mul hR h.1 h.2, indic_average_eq, inner__indic_eq]
  ring

end StepSubEq

variable {L : Type*} [ValLattice L]

theorem intervalIntegrable_eq_gt_step_volume (x : RFiltration L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => ModularVal.le79 (inf_le_inf_right S (x.anti h))

theorem intervalIntegrable_eq_gt_step2 (x : RFiltration L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => ModularVal.le79 (x.anti h)

theorem step_le_step7 {x x' y y' : RFiltration L} (hx : ∀ a, x.step a ≤ x'.step a) (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) :
    (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  rw [step_eq_step7, step_eq_step7]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx _) (hy _)

theorem integral_sub_step_sub {x y : RFiltration L} {R : ℝ} (hm : totalOf L = 1) (hR : 0 ≤ R) (hx : StepSubEq x R)
    (hy : StepSubEq y R) : ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have h := inner__sub_inner__le_nrm_mul_dist (indic (⊤ : L)) y x
  have hn : nrm (indic (⊤ : L)) = 1 := by
    rw [← sq_eq_sq₀ (zero_le_nrm _) zero_le_one, nrm_indic_pow_eq, one_pow, ← hm, totalOf]
  rw [hn, one_mul, inner__eq_inner_ _ y, inner__eq_inner_ _ x, hx.inner__indic_eq2 hR, hy.inner__indic_eq2 hR] at h
  simp only [inf_top_eq] at h
  rw [intervalIntegral.integral_sub (intervalIntegrable_eq_gt_step2 y _ _) (intervalIntegrable_eq_gt_step2 x _ _)]
  linarith

theorem tendsto_eq_gt_aux_atTop (x : RFiltration L) : Tendsto (fun n : ℕ => x.aux11 n) atTop (𝓝 x) := by
  have hsq : Tendsto (fun n : ℕ => ∫ a, (max (|a| - (n : ℝ≥0)) 0) ^ 2 ∂x.lawOn) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.lawOn)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (memLp_lawOn x).integrable_sq (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
    · rw [Real.norm_eq_abs, abs_sq, ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (NNReal.coe_nonneg _)) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [NNReal.coe_natCast, max_eq_right (sub_nonpos.2 hn)]
      simp
  simp only [← dist_aux_pow_eq_integral_max_abs, integral_zero] at hsq
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm] using hsq.sqrt

theorem continuous_inner_ {X : Type*} [MetricSpace X] [MetricCone X] (x : X) : Continuous (inner_ x) := by
  unfold inner_ nrm
  fun_prop

private theorem aux_step_eq_step (x : RFiltration L) {A : ℝ≥0} {a : ℝ} (h : |a| < A) : (x.aux11 A).step a = x.step a := by
  rw [abs_lt] at h
  rw [aux_step_eq_le, ite_eq_right h.1.not_ge, ite_eq_left h.2.le]

private theorem integral_step_eq_sub (y : RFiltration L) {l a : ℝ} (h : l ≤ a) :
    ∫ c in l..a, val (y.step c ⊓ y.step a) = (a - l) * val (y.step a) := by
  rw [intervalIntegral.integral_congr (g := fun _ => val (y.step a)) fun c hc => ?_]
  · simp
  · rw [uIcc_of_le h] at hc
    simp only [inf_eq_right.2 (y.anti hc.2)]

theorem mul_step_le_inner_ (x : RFiltration L) (a : ℝ) : a * val (x.step a) ≤ inner_ (indic (x.step a)) x := by
  refine ge_of_tendsto (((continuous_inner_ _).tendsto x).comp (tendsto_eq_gt_aux_atTop x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.aux11 n
  have hy : StepSubEq y n := StepSubEq.aux11 n x
  have e : x.step a = y.step a := (aux_step_eq_step x (by simpa using hn)).symm
  have h₁ := integral_step_eq_sub y ha.1.le
  have h₂ : 0 ≤ ∫ c in a..n, val (y.step c ⊓ y.step a) :=
    intervalIntegral.integral_nonneg ha.2.le fun _ _ => zero_le28 _
  rw [Function.comp, inner__eq_inner_, e, hy.inner__indic_eq2 n.cast_nonneg, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_eq_gt_step_volume y _ _ a) (intervalIntegrable_eq_gt_step_volume y _ a _)]
  linarith

theorem inner__indic_top_sub (x : RFiltration L) (a : ℝ) :
    inner_ (indic ⊤) x - inner_ (indic (x.step a)) x ≤ a * (totalOf L - val (x.step a)) := by
  refine le_of_tendsto ((((continuous_inner_ _).sub (continuous_inner_ _)).tendsto x).comp (tendsto_eq_gt_aux_atTop x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.aux11 n
  have hy : StepSubEq y n := StepSubEq.aux11 n x
  have e : x.step a = y.step a := (aux_step_eq_step x (by simpa using hn)).symm
  have h₁ := integral_step_eq_sub y ha.1.le
  have h₂ : ∫ c in a..n, val (y.step c ⊓ y.step a) = ∫ c in a..n, val (y.step c ⊓ ⊤) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le ha.2.le] at hc
    simp only [inf_eq_left.2 (y.anti hc.1), inf_top_eq]
  have h₃ : ∫ c in -(n : ℝ)..a, val (y.step c ⊓ ⊤) ≤ (a + n) * totalOf L := by
    simpa using intervalIntegral.integral_mono_on ha.1.le (intervalIntegrable_eq_gt_step_volume y ⊤ _ _)
      (intervalIntegrable_const (c := totalOf L)) fun _ _ => le_totalOf2 _
  rw [Function.comp, Pi.sub_apply, inner__eq_inner_, inner__eq_inner_ _ y, e, hy.inner__indic_eq2 n.cast_nonneg, hy.inner__indic_eq2 n.cast_nonneg,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_eq_gt_step_volume y ⊤ _ a) (intervalIntegrable_eq_gt_step_volume y ⊤ a _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_eq_gt_step_volume y (y.step a) _ a) (intervalIntegrable_eq_gt_step_volume y (y.step a) a _)]
  change _ - n * totalOf L - _ ≤ _
  linarith

end CoreLib.ModP
