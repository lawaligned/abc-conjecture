module

public import Arithmetic.CoreLib.RFiltration.InnerIndicStepEqInnerIndicStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem measurable_eq_gt {β : Type*} [MeasurableSpace β] (χ : α → β) : Measurable fun a => χ (s a) :=
  fun t _ => by
    have : (fun a => χ (s a)) ⁻¹' t = ⋃ S ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {S} := by ext; simp
    rw [this]
    exact (fin.subset inter_subset_left).measurableSet_biUnion fun S _ =>
      (ordConnected_singleton.preimage_anti anti).measurableSet

theorem integrable_eq_gt_sub {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T) (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun S => |χ S|).bddAbove
  have field91 : Measurable fun a => χ (s a) - if a ≤ 0 then χ T else 0 :=
    (measurable_eq_gt anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have bounded : IntegrableOn (fun a => χ (s a) - if a ≤ 0 then χ T else 0) (Icc (min lo 0) (max hi 1)) :=
    Measure.integrableOn_of_bounded (M := C + |χ T|) measure_Icc_lt_top.ne field91.aestronglyMeasurable
      (.of_forall fun a => (abs_sub _ _).trans
        (add_le_add (hC ⟨_, mem_range_self a, rfl⟩) (by split_ifs <;> simp)))
  refine bounded.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [not_le, lt_min_iff] at h
    rw [low a h.1.le, ite_eq_left h.2.le, sub_self]
  · rw [not_le, max_lt_iff] at h
    rw [high a h.1.le, ite_eq_right (by linarith [h.2]), h₀, sub_self]
end Chain

namespace RFiltration
open MetricCone ModularVal
variable {L : Type*} [ValLattice L]

theorem integralIoi_eq_integral_step_sub_le_zero {deg : L → ℝ} {x : RFiltration L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integralIoiZeroStepAdd deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, integralIoiZeroStepAdd]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem Eq5.integral_le {x : RFiltration L} {R : ℝ} (hR : Eq5 x R) (h6 : 0 ≤ R) (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => c) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  refine (integral_mono (integrable_eq_gt_step hx χ h₀ h₁) int fun a => ?_).trans_eq ?_
  · by_cases ha : a ∈ Ioc (-R) R
    · rw [indicator_of_mem ha]; exact h a
    · rw [indicator_of_notMem ha]
      rcases not_and_or.1 ha with h' | h'
      · rw [hR.low a (not_lt.1 h'), h₁]
      · rw [hR.high a (not_le.1 h'), h₀]
  · rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring

theorem tendsto_eq_gt_integral_zero {ι : Type*} {l : Filter ι} {x : RFiltration L} (hx : (range x.step).Finite) (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := aux152 hx
  have bound : Tendsto (fun i => 2 * (R : ℝ) * ∑ S ∈ hx.toFinset, |χ i S|) l (𝓝 0) := by
    simpa using (tendsto_finsetSum hx.toFinset fun S _ => (lim S).abs).const_mul (2 * (R : ℝ))
  refine squeeze_zero_norm (fun i => norm_integral_le_integral_norm _ |>.trans ?_) bound
  exact hR.integral_le R.coe_nonneg hx (fun S => |χ i S|) (by simp [h₀]) (by simp [h₁]) fun a =>
    Finset.single_le_sum (f := fun S => |χ i S|) (fun _ _ => abs_nonneg _) (hx.mem_toFinset.2 (mem_range_self a))

section Sec96
variable {L' : Type*} [ValLattice L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L') (fn94 : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem tendsto_eq_gt_inner__indic_pushforward_sub (S : L) {y : RFiltration L} (hy : (range y.step).Finite) :
    Tendsto (fun i => inner_ (indic (f i S)) (pushforward (f i) (fn94 i) (ht i) y) - inner_ (indic S) y) l (𝓝 0) := by
  refine (tendsto_eq_gt_integral_zero hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T)) (fun i => ?_) (fun i => ?_)
    fun T => by simpa using (lim S T).sub_const (val (S ⊓ T))).congr fun i => ?_
  · simp [bot_eq_bot4 (f i) (fn94 i), ValLattice.val_bot]
  · simp [ht, fn94]
  · rw [inner__indic_eq_integral_step_sub_le, inner__indic_eq_integral_step_sub_le, ← integral_sub (integrable_eq_gt_step_sub_le_zero2 _ _)
      (integrable_eq_gt_step_sub_le_zero2 _ _)]
    simp only [pushforward_step_eq_step, fn94, sub_sub_sub_cancel_right]

private theorem tendsto_eq_gt_inner__pushforward_sub_inner_ {x y : RFiltration L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    Tendsto (fun i => inner_ (pushforward (f i) (fn94 i) (ht i) x) (pushforward (f i) (fn94 i) (ht i) y) - inner_ x y) l (𝓝 0) := by
  refine (tendsto_eq_gt_integral_zero hx (fun i S => inner_ (indic (f i S)) (pushforward (f i) (fn94 i) (ht i) y) - inner_ (indic S) y)
    (fun i => ?_) (fun i => ?_) fun S => tendsto_eq_gt_inner__indic_pushforward_sub f fn94 ht lim S hy).congr fun i => ?_
  · simp [bot_eq_bot4 (f i) (fn94 i), indic_bot_eq_zero]
  · simp [ht, inner__indic_top_eq_average, pushforward_average_eq_average]
  · rw [inner__eq_inner__indic_step_sub, inner__eq_inner__indic_step_sub, ← integral_sub (integrable_eq_gt3 _ _) (integrable_eq_gt3 _ _)]
    simp only [pushforward_step_eq_step, pushforward_average_eq_average, sub_sub_sub_cancel_right]

theorem tendsto_eq_gt_inner__pushforward_inner_ (x y : RFiltration L) :
    Tendsto (fun i => inner_ (pushforward (f i) (fn94 i) (ht i) x) (pushforward (f i) (fn94 i) (ht i) y)) l (𝓝 (inner_ x y)) := by
  have nrm_eq_nrm : ∀ i z, nrm (pushforward (f i) (fn94 i) (ht i) z) = nrm z := fun i z => (inner__le_inner__pushforward_and_nrm _ _ _ z z).2
  have short : ∀ i z z', dist (pushforward (f i) (fn94 i) (ht i) z) (pushforward (f i) (fn94 i) (ht i) z') ≤ dist z z' :=
    fun i z z' => by simpa using (lipschitzWith_one_pushforward (f i) (fn94 i) (ht i)).dist_le_mul z z'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', -, hx', -, natDegreeLe⟩ := range_step_finite_and x (ε := ε / 5 / (nrm y + 1)) (by have := zero_le_nrm y; positivity)
  obtain ⟨y', -, hy', -, natDegreeLe2⟩ := range_step_finite_and y (ε := ε / 5 / (nrm x' + 1)) (by have := zero_le_nrm x'; positivity)
  rw [lt_div_iff₀ (by have := zero_le_nrm y; positivity)] at natDegreeLe
  rw [lt_div_iff₀ (by have := zero_le_nrm x'; positivity)] at natDegreeLe2
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_eq_gt_inner__pushforward_sub_inner_ f fn94 ht lim hx' hy') (ε / 5) (by positivity)]
    with i hi
  have h₁ := abs_inner__sub_inner_ y x x'
  have h₂ := abs_inner__sub_inner_ x' y y'
  have h₃ := (abs_inner__sub_inner_ (pushforward (f i) (fn94 i) (ht i) y) _ _).trans
    (mul_le_mul_of_nonneg_left (short i x x') (zero_le_nrm _))
  have h₄ := (abs_inner__sub_inner_ (pushforward (f i) (fn94 i) (ht i) x') _ _).trans
    (mul_le_mul_of_nonneg_left (short i y y') (zero_le_nrm _))
  rw [nrm_eq_nrm] at h₃ h₄
  rw [inner__eq_inner_ y, inner__eq_inner_ y] at h₁
  rw [inner__eq_inner_ (pushforward (f i) (fn94 i) (ht i) y), inner__eq_inner_ (pushforward (f i) (fn94 i) (ht i) y)] at h₃
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h₁ h₂ h₃ h₄
  constructor <;> linarith [dist_nonneg (x := x) (y := x'), dist_nonneg (x := y) (y := y')]
end Sec96

end RFiltration
end CoreLib
