module

public import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib

theorem sum_mem_ioc_add (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i = ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have : Finset.Ioc m (m + (N + 1 : ℕ)) = insert (m + N + 1) (Finset.Ioc m (m + N)) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem sum_mem_ioc_add_sub_add_one (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_mem_ioc_add, ih]
    push_cast
    ring_nf

theorem aux94 {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (subLe : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ with ha
    have e : ((m : ℝ) + (N + 1 : ℕ)) * δ = a + δ := by push_cast; ring
    have e' : ((m + N + 1 : ℤ) : ℝ) * δ = a + δ := by push_cast; ring
    have last : |(∫ s in a..(a + δ), g s) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      have : (∫ s in a..(a + δ), g s) - δ * g (a + δ) = ∫ s in a..(a + δ), (g s - g (a + δ)) := by
        rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [this]
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
        (f := fun s => g s - g (a + δ)) (C := φ * (h a - h (a + δ)) + ε) fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have := mul_le_mul_of_nonneg_left (anti hs.1.le) hφ
          exact (subLe s _ hs.2).trans (by linarith)
      rwa [add_sub_cancel_left, abs_of_pos hδ, mul_comm] at bound
    rw [sum_mem_ioc_add, e, e', ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have := abs_add_le _ _ |>.trans (add_le_add ih last)
    convert this using 2
    · ring
    · push_cast; ring

namespace RFiltration
open MetricCone ModularVal
variable {L : Type*} [ValLattice L]

theorem Eq5.mono {x : RFiltration L} {R R' : ℝ} (h : Eq5 x R) (le : R ≤ R') : Eq5 x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem Eq5.smul {x : RFiltration L} {R : ℝ} (h : Eq5 x R) (ξ : ℝ≥0) : Eq5 (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_ge_zero_smul, NNReal.coe_zero, zero_mul]
    exact ⟨fun a ha => const_rFiltration_step_eq_top (by simpa using ha), fun a ha => const_rFiltration_step_eq ha⟩
  · have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [smul_step_step hξ]
    · exact h.low _ (by rw [div_le_iff₀ hpos]; linarith)
    · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hpos]; linarith)

theorem Eq5.aux_eq4 {x : RFiltration L} {R : ℝ≥0} (h : Eq5 x R) : x.aux11 R = x := by
  ext a
  rw [aux_step_eq_le]
  split_ifs with h₁ h₂
  exacts [(h.low a h₁).symm, rfl, (h.high a (not_le.1 h₂)).symm]

theorem Eq5.nrm_le2 {x : RFiltration L} {R : ℝ} (h : Eq5 x R) (hR : 0 ≤ R) (hm : totalOf L ≤ 1) : nrm x ≤ R :=
  (sq_le_sq₀ (zero_le_nrm x) hR).1 <| (nrm_pow_le_pow (h.low _ le_rfl) h.high).trans <|
    mul_le_of_le_one_right (sq_nonneg R) hm

theorem aux_zero_step_le_step (x : RFiltration L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.aux26 δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _

theorem Eq5.aux26 {x : RFiltration L} {R δ : ℝ} (h : Eq5 x R) (hδ : 0 < δ) : Eq5 (x.aux26 δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((aux_zero_step_le_step x hδ a).trans (h.high a (by linarith)).le)

theorem Eq5.range_aux_zero_step_finite {x : RFiltration L} {R δ : ℝ} (h : Eq5 x R) (hδ : 0 < δ) :
    (range (x.aux26 δ 0 hδ).step).Finite := by
  have := range_aux_step_finite x 0 hδ (R + δ).toNNReal
  rwa [((h.aux26 hδ).mono (Real.le_coe_toNNReal _)).aux_eq4] at this

theorem Eq5.integral_aux_zero_step {x : RFiltration L} {R δ : ℝ} (h : Eq5 x R) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.aux26 δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have fn167 : ∀ i : ℤ, (x.aux26 δ 0 hδ).step (δ * i) = x.step (δ * i) := fun i => by
    rw [aux_step_eq_step_add_mul_sub, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  have hW := (h.aux26 hδ).mono hK
  rw [integral_eq_mul_sum hδ (r := K) (fun a => by rw [fn167, aux_step_eq_step_add_mul_sub, zero_add, sub_zero])
    (fun a ha => by rw [hW.low a ha, h₁]) fun a ha => by rw [hW.high a ha, h₀]]
  simp only [mul_comm _ δ, fn167]

theorem Eq5.aux199 {x : RFiltration L} {R φ ε δ : ℝ} (h : Eq5 x R) (fin : (range x.step).Finite)
    (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (subLe : ∀ a b, a ≤ b → |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * totalOf L + 2 * K * ε) := by
  have int := integrable_eq_gt_step fin χ h₀ h₁
  have main := aux94 hδ hφ (fun a b => int.intervalIntegrable)
    (fun a b hab => le79 (x.anti hab)) subLe (-K) (2 * K)
  have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
  have e₂ : (((-K : ℤ) : ℝ) + (2 * K : ℕ)) * δ = K * δ := by push_cast; ring
  have e₃ : ((-K : ℤ) : ℝ) * δ = -(K * δ) := by push_cast; ring
  have hW := h.mono hK
  rw [e₁, e₂, e₃, intervalIntegral.integral_eq_integral_of_support_subset] at main
  · refine main.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hφ) (by simp)) hδ.le)
    linarith [le_totalOf2 (x.step (-(K * δ))), zero_le28 (x.step (K * δ))]
  · intro a ha
    by_contra hn
    refine ha (?_ : χ (x.step a) = 0)
    rcases not_and_or.1 hn with h' | h'
    · rw [hW.low a (not_lt.1 h'), h₁]
    · rw [hW.high a (not_le.1 h'), h₀]

theorem dist_aux_eq_abs (hm : totalOf L = 1) (x : RFiltration L) (c : ℝ) : dist (x.aux30 c) x = |c| := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq_eq_abs, dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, inner__aux_eq_inner_,
    inner__aux_eq_inner__add_mul_average, inner__aux_eq_inner_, aux_average_eq_average, hm]
  congr 1
  ring

theorem abs_average_sub_average (hm : totalOf L = 1) (x y : RFiltration L) : |x.average - y.average| ≤ dist x y := by
  have h := abs_inner__sub_inner_ (const 1) x y
  have e : nrm (const 1 : RFiltration L) = 1 := by
    rw [← Real.sqrt_sq (zero_le_nrm _), ← inner__eq_nrm_pow2, inner__const_eq_mul, eq163, hm]
    simp
  rwa [inner__const_eq_mul, inner__const_eq_mul, e, one_mul, one_mul, one_mul] at h

theorem dist_average_le_mul (hm : totalOf L = 1) (x y : RFiltration L) : dist x.average2 y.average2 ≤ 2 * dist x y := by
  have h₁ := dist_triangle x.average2 (y.aux30 (-x.average)) y.average2
  have h₂ : dist x.average2 (y.aux30 (-x.average)) = dist x y := dist_aux_eq_dist2 x y _
  have h₃ : dist (y.aux30 (-x.average)) y.average2 = |y.average - x.average| := by
    rw [← dist_aux_eq_abs hm y.average2, average2, aux_eq_aux_add]
    congr 2
    ring
  have h₄ := abs_average_sub_average hm y x
  rw [dist_comm] at h₄
  linarith

end RFiltration
end CoreLib
