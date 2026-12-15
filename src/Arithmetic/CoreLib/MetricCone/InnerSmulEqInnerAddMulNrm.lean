module

public import Arithmetic.CoreLib.MetricCone.NrmGeodPtPowEq

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib.MetricCone.NSAbsZeroEq
open Convexity

variable {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X]

theorem one_div_mem_icc_zero_one : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

theorem eq70 (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, mid_eq_mid]

theorem inner__add_inner__inner_ (z x y : X) : inner_ z x + inner_ z y ≤ inner_ z (x ⊞₂ y) := by
  have h := memIcc_inner_ z x y _ one_div_mem_icc_zero_one
  rw [box, inner__smul_eq_mul_inner_2, mid, NNReal.coe_ofNat]
  linarith

theorem nrm_pow_eq_nrm_pow_add_nrm (x y : X) : nrm (x ⊞₂ y) ^ 2 = nrm x ^ 2 + nrm y ^ 2 + 2 * inner_ x y := by
  rw [box, nrm_smul_eq_mul_nrm, mul_pow, mid, nrm_geodPt_pow_eq x y one_div_mem_icc_zero_one, NNReal.coe_ofNat]; ring

theorem dist_dist2 (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have h := dist_geodPt_le_one_sub_mul_dist x y x' y' one_div_mem_icc_zero_one
  rw [box, box, distSmulEq, mid, mid, NNReal.coe_ofNat]
  linarith

theorem inner__eq_inner__add_inner_ (x y : X) : inner_ x (x ⊞₂ y) = nrm x ^ 2 + inner_ x y := by
  have h := dist_pow_eq_pow_add x (geodPt x y (1 / 2))
  rw [dist_geodPt_eq_mul_dist x y one_div_mem_icc_zero_one, mul_pow, dist_pow_eq_pow_add x y, nrm_geodPt_pow_eq x y one_div_mem_icc_zero_one] at h
  rw [box, inner__smul_eq_mul_inner_2, mid, NNReal.coe_ofNat]
  linarith

theorem dist_eq_nrm2 (x y : X) : dist x (x ⊞₂ y) = nrm y := by
  rw [← pow_left_inj₀ dist_nonneg (zero_le_nrm y) two_ne_zero, dist_pow_eq_pow_add, inner__eq_inner__add_inner_, nrm_pow_eq_nrm_pow_add_nrm]; ring

theorem inner__sub_inner__sub_inner__add_inner_ (x x' y y' : X) : inner_ x y - inner_ x' y - inner_ x y' + inner_ x' y' ≤ dist x x' * dist y y' := by
  have h := aux22 x x' y y'
  simp only [dist_pow_eq_pow_add] at h
  linarith

theorem continuous_eq_gt_one : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (dist_dist2 _ _ _ _).trans ?_).continuous
  have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [NNReal.coe_ofNat]
  linarith

theorem eq298 {w x y : X} (h : nrm w ≤ nrm (x ⊞₂ y)) (h' : nrm (x ⊞₂ y) ^ 2 ≤ inner_ w x + inner_ w y) : w = x ⊞₂ y := by
  have h₁ := pow_le_pow_left₀ (zero_le_nrm w) h 2
  have h₂ := inner__add_inner__inner_ w x y
  exact eq201 (by linarith)

theorem eq264 {w x y : X} (h : nrm w ^ 2 ≤ nrm (x ⊞₂ y) ^ 2) (h' : nrm (x ⊞₂ y) ^ 2 ≤ inner_ w x + inner_ w y) :
    w = x ⊞₂ y := eq298 (le_of_sq_le_sq h (zero_le_nrm _)) h'

theorem smul_eq_smul (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box, box, mid, mid, ← smul_geodPt_eq_geodPt_smul a x y one_div_mem_icc_zero_one, ← mul_smul, ← mul_smul, mul_comm]

theorem smul_eq_add_smul5 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box, mid, geodPt_smul_eq_smul x (c := (a + b) / 2) one_div_mem_icc_zero_one (by push_cast; ring), ← mul_smul,
    mul_div_cancel₀ _ two_ne_zero]

theorem zero_eq (x : X) : x ⊞₂ 0 = x := by
  simpa only [one_smul, zero_smul', add_zero] using smul_eq_add_smul5 1 0 x

theorem geodPt_eq_one_sub_toNNReal_smul_toNNReal (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    geodPt x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have h₁ : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have h₂ : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hn : nrm ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y) ^ 2 =
      (1 - t) ^ 2 * nrm x ^ 2 + t ^ 2 * nrm y ^ 2 + 2 * t * (1 - t) * inner_ x y := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, nrm_smul_eq_mul_nrm, inner__smul_eq_inner_, h₁, h₂]; ring
  refine eq264 (by rw [hn, nrm_geodPt_pow_eq x y ht]) ?_
  have hx := mul_le_mul_of_nonneg_left (memIcc_inner_ x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (memIcc_inner_ y x y t ht) ht.1
  rw [inner__eq_nrm_pow2] at hx hy
  rw [inner__eq_inner_ y x] at hy
  rw [hn, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, h₁, h₂, inner__eq_inner_ (geodPt x y t) x, inner__eq_inner_ (geodPt x y t) y]
  linarith

theorem inner__smul_eq_inner__add_mul_nrm (V x : X) (s : ℝ≥0) : inner_ V (x ⊞₂ s • V) = inner_ V x + s * nrm V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zero_smul', zero_eq]
  have h := inner__eq_inner__add_inner_ (s • V) x
  rw [eq70, inner__smul_eq_mul_inner_, inner__smul_eq_mul_inner_, nrm_smul_eq_mul_nrm] at h
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs) ?_
  rw [h]; ring

theorem smul_eq_add_smul4 (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have hn : nrm (x ⊞₂ (s + r) • V) ^ 2 = nrm x ^ 2 + (s + r) ^ 2 * nrm V ^ 2 + 2 * (s + r) * inner_ V x := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, inner__eq_inner_ x, NNReal.coe_add]; ring
  refine eq264 (le_of_eq ?_) ?_
  · rw [hn, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, inner__eq_inner_ _ V, inner__eq_inner_ _ V,
      inner__smul_eq_inner__add_mul_nrm]
    ring
  · have hx := inner__add_inner__inner_ x (x ⊞₂ s • V) (r • V)
    rw [inner__eq_inner__add_inner_, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, inner__eq_inner_ x V] at hx
    rw [hn, inner__smul_eq_mul_inner_2, inner__eq_inner_ (_ ⊞₂ _) x, inner__eq_inner_ (_ ⊞₂ _) V, inner__smul_eq_inner__add_mul_nrm, inner__smul_eq_inner__add_mul_nrm, NNReal.coe_add]
    linarith

theorem antitone_ge_zero_eq_gt_dist_smul (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := fun s t hst => by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [smul_eq_add_smul4, dist_self, add_zero] using dist_dist2 (x ⊞₂ s • V) (r • V) (y ⊞₂ s • V) (r • V)

theorem sum_mem_range_inner__le_inner__aux (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, inner_ z (x i) ≤ inner_ z (aux14 x n) := by
  induction n with
  | zero => simp [aux14, inner__zero_eq_zero3]
  | succ n ih =>
    rw [Finset.sum_range_succ, aux14]
    exact (add_le_add_left ih _).trans (inner__add_inner__inner_ _ _ _)

theorem absZero_eq_ge_zero_add_one_inv (x : ℕ → X) (n : ℕ) : absZeroEq7 x n = ((n : ℝ≥0) + 1)⁻¹ • aux14 x (n + 1) := by
  induction n with
  | zero => simp [absZeroEq7, aux14, eq70 (0 : X), zero_eq]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 2 := by positivity
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have h₁ : (1 - 1 / (n + 2) : ℝ).toNNReal * ((n : ℝ≥0) + 1)⁻¹ = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
      push_cast
      field_simp
      ring
    have h₂ : (1 / (n + 2) : ℝ).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ ht.1]
      push_cast
      rw [one_div, add_assoc, one_add_one_eq_two]
    rw [absZeroEq7, geodPt_eq_one_sub_toNNReal_smul_toNNReal _ _ ht, ih, ← mul_smul, h₁, h₂, ← smul_eq_smul, aux14.eq_2 x (n + 1)]

section Flat
variable {K : Set X} {x y z : X}

theorem eq374 (h : ZeroMemSmulGeZero K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxy := h.box x hx y hy
  have hn : nrm (x ⊞₂ y ⊞₂ z) ^ 2 = nrm (x ⊞₂ (y ⊞₂ z)) ^ 2 := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, inner__eq_inner_ _ z, h.add x hx y hy z hz, h.add y hy z hz x hx,
      inner__eq_inner_ z x, inner__eq_inner_ z y]
    ring
  refine eq264 hn.le (le_of_eq ?_)
  have hw := h.box _ hxy z hz
  rw [← hn, h.add y hy z hz _ hw, ← add_assoc, ← h.add x hx y hy _ hw, ← h.add _ hxy z hz _ hw, inner__eq_nrm_pow2]

end Flat

end CoreLib.MetricCone.NSAbsZeroEq
