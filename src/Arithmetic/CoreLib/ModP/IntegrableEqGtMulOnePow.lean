module

public import Arithmetic.CoreLib.ModP.ImpGeZeroDivMeasurable
public import Arithmetic.CoreLib.NSEq.Lemmas

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace CoreLib.ModP.NSClosed2
open ImpGeZeroDivMeasurable
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}

theorem one_lt2 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem eqZero_zero_eq_zero (μ : ℝ) : eqZeroMul p 0 μ = 0 := ite_eq_left rfl
omit [Fact p.Prime] in
theorem eqZero_eq_mul_pow (ht : 0 < t) (μ : ℝ) : eqZeroMul p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := ite_eq_right ht.ne'
theorem le_eqZero_and_eqZero2 (ht : 0 < t) (hμ : 0 < μ) : t ≤ eqZeroMul p t μ ∧ eqZeroMul p t μ < p * t :=
  eqZero_eq_mul_pow (p := p) ht μ ▸ NSEq2.mem61 one_lt2 ht hμ
theorem eqZero_eq_mul_pow2 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n) (h₂ : μ * (p : ℝ) ^ n < p * t) :
    eqZeroMul p t μ = μ * (p : ℝ) ^ n := by
  rw [eqZero_eq_mul_pow ht, NSEq2.eq301 one_lt2 hμ (NSEq2.mem61 one_lt2 ht hμ) ⟨h₁, h₂⟩]
theorem eqZero_eq2 (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : eqZeroMul p t μ = μ := by
  simpa using eqZero_eq_mul_pow2 (p := p) ht (ht.trans_le h₁) (n := 0) (by simpa) (by simpa)
theorem eqZero_mul_eq_eqZero (hμ : 0 < μ) (ht : 0 ≤ t) : eqZeroMul p t (p * μ) = eqZeroMul p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [eqZero_zero_eq_zero, eqZero_zero_eq_zero]
  have hp : (0 : ℝ) < p := one_pos.trans one_lt2
  have e : ∀ n : ℤ, p * μ * (p : ℝ) ^ (n - 1) = μ * (p : ℝ) ^ n := fun n => by
    rw [zpow_sub_one₀ hp.ne']; field_simp
  have h := NSEq2.mem61 (one_lt2 (p := p)) ht hμ
  rw [eqZero_eq_mul_pow ht μ, ← e]
  exact eqZero_eq_mul_pow2 ht (mul_pos hp hμ) (e _ ▸ h.1) (e _ ▸ h.2)
theorem eqZero_eq_eqZero (ht : 0 < t) (hμ : 0 < μ) (h : eqZeroMul p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, eqZeroMul p s μ = eqZeroMul p t μ := by
  have hw := le_eqZero_and_eqZero2 (p := p) ht hμ
  have h₂ : ∀ᶠ s in 𝓝 t, eqZeroMul p t μ < p * s :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hw.2)
  filter_upwards [lt_mem_nhds ht, gt_mem_nhds (lt_of_le_of_ne hw.1 h.symm), h₂] with s hs h₁ h₂
  rw [eqZero_eq_mul_pow ht] at h₁ h₂ ⊢
  exact eqZero_eq_mul_pow2 hs hμ h₁.le h₂
omit [Fact p.Prime] in
theorem measurable_eq_gt_eqZero {f : ℝ → ℝ} (hf : Measurable f) : Measurable fun μ => eqZeroMul p (f μ) μ := by
  refine Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
  exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp (((hf.div measurable_id).log.div_const _).ceil)

def mul5 (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - eqZeroMul p t μ|
omit [Fact p.Prime] in
theorem zero_le_mul2 : 0 ≤ mul5 p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem mul_pow_eq_add_one_mul_div : mul5 p t μ ^ 2 = ((p + 1) * t / 2 - eqZeroMul p t μ) ^ 2 := sq_abs _
theorem mul_le_sub_one_mul_div (ht : 0 ≤ t) (hμ : 0 < μ) : mul5 p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [mul5, eqZero_zero_eq_zero]
  have hw := le_eqZero_and_eqZero2 (p := p) ht hμ
  exact abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
theorem mul_le_add_one_div_mul (ht : 0 ≤ t) (hμ : 0 < μ) : mul5 p t μ ≤ (p + 1) / 2 * t :=
  (mul_le_sub_one_mul_div ht hμ).trans (by linarith)
theorem mul_le_abs_add (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) : mul5 p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact ((mul_le_add_one_div_mul le_rfl hμ).trans_eq (mul_zero _)).trans (abs_nonneg _)
  have h := mul_le_sub_one_mul_div (p := p) ht hμ
  rcases lt_or_ge (μ * (p : ℝ) ^ n) t with h₁ | h₁
  · exact h.trans (le_abs.2 (.inl (by linarith)))
  rcases lt_or_ge (μ * (p : ℝ) ^ n) (p * t) with h₂ | h₂
  · rw [mul5, eqZero_eq_mul_pow2 ht' hμ h₁ h₂]
  · exact h.trans (le_abs.2 (.inr (by linarith)))
theorem mul_le_mul_add_one_div_mul (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    mul5 p t μ ≤ mul5 p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [sub_zero, abs_of_nonneg ht]
    linarith [mul_le_add_one_div_mul (p := p) ht hμ, zero_le_mul2 (p := p) (t := 0) (μ := μ)]
  refine (mul_le_abs_add ht hμ ⌈Real.logb p (s / μ)⌉).trans ?_
  rw [← eqZero_eq_mul_pow hs, mul5, ← abs_of_pos (show (0 : ℝ) < (p + 1) / 2 by positivity), ← abs_mul]
  refine le_of_eq_of_le ?_ (abs_add_le _ _)
  congr 1
  ring
theorem aux223 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |mul5 p t μ - mul5 p s μ| ≤ (p + 1) / 2 * |t - s| := by
  have h₁ := mul_le_mul_add_one_div_mul (p := p) hs ht hμ
  have h₂ := mul_le_mul_add_one_div_mul (p := p) ht hs hμ
  rw [abs_sub_comm s t] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem aux273 (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |mul5 p t μ ^ 2 - mul5 p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h : mul5 p t μ + mul5 p s μ ≤ (p + 1) / 2 * (t + s) := by
    linarith [mul_le_add_one_div_mul (p := p) ht hμ, mul_le_add_one_div_mul (p := p) hs hμ]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg zero_le_mul2 zero_le_mul2)]
  refine (mul_le_mul h (aux223 hs ht hμ) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring
omit [Fact p.Prime] in
theorem mul_eq_mul_div (hμ : 0 < μ) : mul5 p t μ = μ * mul5 p (t / μ) 1 := by
  have h : eqZeroMul p t μ = μ * eqZeroMul p (t / μ) 1 := by
    simp only [eqZeroMul, div_eq_zero_iff, hμ.ne', or_false, div_one, one_mul]
    split_ifs <;> simp
  rw [mul5, mul5, h, ← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ]
  congr 1
  field_simp
theorem continuousOn_mul_ioi_zero (ht : 0 ≤ t) : ContinuousOn (mul5 p t) (Ioi 0) := by
  have h : ContinuousOn (fun s => mul5 p s 1) (Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := (p + 1) / 2) fun x hx y hy => by
      simpa [Real.dist_eq] using aux223 (p := p) hy hx one_pos).continuousOn
  refine ContinuousOn.congr (continuousOn_id.mul (h.comp (f := fun μ => t / μ) ?_ ?_)) fun μ hμ => mul_eq_mul_div hμ
  · exact continuousOn_const.div continuousOn_id fun μ hμ => ne_of_gt hμ
  · exact fun μ hμ => div_nonneg ht (le_of_lt hμ)

section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem integralMul_eq_integral_mul (γ : ImpGeZeroDivMeasurable (p := p)) : γ.integralMulAdd m = ∫ μ, 2 * mul5 p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [integralMulAdd, mul_pow_eq_add_one_mul_div]
include h
omit [Fact p.Prime] in
theorem integrable4 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) :
    Integrable f m :=
  .of_bound hf.aestronglyMeasurable C ((show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono hC)
theorem integrable_eq_gt_mul_one_pow (γ : ImpGeZeroDivMeasurable (p := p)) : Integrable (fun μ => 2 * mul5 p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine (integrable4 h ?_ (((p + 1) / 2 * C) ^ 2) fun μ hμ => ?_).const_mul 2
  · exact (((hγ.const_mul _).div_const 2).sub (measurable_eq_gt_eqZero hγ)).abs.pow_const 2
  · have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ zero_le_mul2 ((mul_le_add_one_div_mul (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans ?_) 2
    exact mul_le_mul_of_nonneg_left hle (by positivity)
end Integral

end CoreLib.ModP.NSClosed2
