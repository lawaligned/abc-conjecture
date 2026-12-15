module

public import Arithmetic.CoreLib.Convexity.GeodPtEqGeodPt

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace CoreLib
namespace Convexity
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def distZeroPow (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ := (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem field_eq {n : X} {b : ℝ} (h : Tendsto (distZeroPow γ n) atTop (𝓝 b)) : field5 γ n = b := h.limUnder_eq

theorem field_eq_gt_eq {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g) (γ : ℝ≥0 → X) (n : X) :
    field5 (fun t => g (γ t)) (g n) = field5 γ n := by
  simp only [field5, hg.dist_eq]

theorem tendsto_ge_zero_eq_gt_div_mul (a : ℝ) : Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id |>.const_mul_atTop two_pos)

theorem zero_eq_zero22 (γ : ℝ≥0 → X) : field5 γ (γ 0) = 0 :=
  field_eq (tendsto_const_nhds.congr fun t => by rw [distZeroPow, sub_self, zero_div])

theorem distEq_eq_gt_zero (p : X) : DistEqMul (fun _ => p) 0 := fun _ _ => by rw [dist_self, zero_mul]

theorem field_eq_gt_eq_zero (p n : X) : field5 (fun _ => p) n = 0 :=
  field_eq ((tendsto_ge_zero_eq_gt_div_mul (-dist n p ^ 2)).congr fun t => by simp [distZeroPow])

theorem DistEqMul.dist3 (h : DistEqMul γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  rw [h, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]

variable [Convexity X]

theorem DistEqMul.eq_geodPt_div (h : DistEqMul γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = geodPt (γ 0) (γ t) (s / t) := by
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := dist_geodPt_pow_le_one_sub_mul (γ 0) (γ t) (γ s) (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [dist_comm (γ s) (γ 0), h.dist3, h.dist3, h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')] at cn
  have zero : (1 - (s : ℝ) / t) * (c * s) ^ 2 + s / t * (c * (t - s)) ^ 2 - s / t * (1 - s / t) * (c * t) ^ 2 = 0 := by
    field_simp
    ring
  rw [zero] at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cn (sq_nonneg _)))

theorem DistEqMul.antitoneOn_ge_zero_eq (h : DistEqMul γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => distZeroPow γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := dist_geodPt_pow_le_one_sub_mul (γ 0) (γ t) n (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [← h.eq_geodPt_div hst ht, h.dist3] at cn
  simp only [distZeroPow, h.dist3, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (t : ℝ) * dist n (γ s) ^ 2 ≤
      (t - s) * dist n (γ 0) ^ 2 + s * dist n (γ t) ^ 2 - s * (t - s) * t * c ^ 2 := by
    refine (mul_le_mul_of_nonneg_left cn ht'.le).trans_eq ?_
    field_simp
  nlinarith

omit [Convexity X] in
theorem DistEqMul.sub_mul_dist_zero (h : DistEqMul γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ distZeroPow γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0 : ℝ) < t := ht
  have fn103 := dist_triangle n (γ 0) (γ t)
  rw [h.dist3] at fn103
  have sq := pow_le_pow_left₀ dist_nonneg fn103 2
  rw [distZeroPow, h.dist3, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem DistEqMul.field_le_distZero_add (h : DistEqMul γ c) (n : X) : Tendsto (distZeroPow γ n) atTop (𝓝 (field5 γ n)) ∧
    ∀ t, 0 < t → field5 γ n ≤ distZeroPow γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  set g := fun t : ℝ≥0 => distZeroPow γ n t + dist n (γ 0) ^ 2 / (2 * t) with hg
  have anti : Antitone fun t : ℝ≥0 => g (max t 1) := fun s t hst =>
    h.antitoneOn_ge_zero_eq n (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos) (max_le_max_right 1 hst)
  have bdd : BddBelow (range fun t : ℝ≥0 => g (max t 1)) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact h.sub_mul_dist_zero n (lt_max_of_lt_right one_pos)⟩
  have lim : Tendsto g atTop (𝓝 (⨅ t, g (max t 1))) := by
    refine (tendsto_atTop_ciInf anti bdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  have lim' : Tendsto (distZeroPow γ n) atTop (𝓝 (⨅ t, g (max t 1))) := by
    have := lim.sub (tendsto_ge_zero_eq_gt_div_mul (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [field_eq lim']
  refine ⟨lim', fun t ht => le_of_tendsto lim ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.antitoneOn_ge_zero_eq n ht (ht.trans_le hs) hs

theorem DistEqMul.tendsto_distZero_atTop_field (h : DistEqMul γ c) (n : X) : Tendsto (distZeroPow γ n) atTop (𝓝 (field5 γ n)) :=
  (h.field_le_distZero_add n).1

theorem DistEqMul.dist_one_pow_le (h : DistEqMul γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * field5 γ n := by
  have := (h.field_le_distZero_add n).2 1 one_pos
  rw [distZeroPow, h.dist3, NNReal.coe_one] at this
  linarith

theorem DistEqMul.field_sub_field_sub (h : DistEqMul γ c) (h' : DistEqMul γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : (field5 γ n - field5 γ' n) - (field5 γ n' - field5 γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendsto_distZero_atTop_field n).sub (h'.tendsto_distZero_atTop_field n)).sub
    ((h.tendsto_distZero_atTop_field n').sub (h'.tendsto_distZero_atTop_field n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have q := aux22 n n' (γ t) (γ' t)
  have := mul_le_mul_of_nonneg_left (hD t) (dist_nonneg (x := n) (y := n'))
  simp only [distZeroPow, ← sub_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem DistEqMul.abs_field_sub_field_sub_field_sub (h : DistEqMul γ c) (h' : DistEqMul γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : |(field5 γ n - field5 γ' n) - (field5 γ n' - field5 γ' n')| ≤ D * dist n n' := by
  have h₁ := h.field_sub_field_sub h' hD n n'
  have h₂ := h.field_sub_field_sub h' hD n' n
  rw [dist_comm n' n] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem DistEqMul.abs_field_sub_field (h : DistEqMul γ c) (n n' : X) : |field5 γ n - field5 γ n'| ≤ c * dist n n' := by
  simpa only [field_eq_gt_eq_zero, sub_zero] using h.abs_field_sub_field_sub_field_sub (distEq_eq_gt_zero (γ 0))
    (fun t => by rw [dist_comm, h.dist3]) n n'

theorem DistEqMul.continuous_field (h : DistEqMul γ c) : Continuous (field5 γ) :=
  (LipschitzWith.of_dist_le' (K := c) fun n n' => h.abs_field_sub_field n n').continuous

theorem DistEqMul.field_eq_gt_mul (h : DistEqMul γ c) (ξ : ℝ≥0) (n : X) : field5 (fun t => γ (t * ξ)) n = ξ * field5 γ n := by
  rcases eq_zero_or_pos ξ with rfl | hξ
  · simp only [mul_zero, field_eq_gt_eq_zero, NNReal.coe_zero, zero_mul]
  have h6 : (0 : ℝ) < ξ := hξ
  have lim : Tendsto (fun t : ℝ≥0 => t * ξ) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const h6
  refine field_eq ((((h.tendsto_distZero_atTop_field n).comp lim).const_mul (ξ : ℝ)).congr fun t => ?_)
  simp only [distZeroPow, Function.comp, zero_mul, NNReal.coe_mul]
  rcases eq_or_lt_of_le t.coe_nonneg with e | e
  · simp [← e]
  · field_simp

end Convexity
end CoreLib
