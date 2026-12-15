module

public import Arithmetic.CoreLib.ModP.NonemptySpec

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEq20.Spec
open MetricCone Convexity VecImpCovec NSAnd5
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : VecImpCovec a} {lo : ℝ} (S : Spec X lo) (hlo : 0 < lo)
instance : IsFiniteMeasure S.n := S.fin
include hlo

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem le_mul7 : lo ≤ p * lo := le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)
theorem and_eq_gt_inv : And2 S.n fun x => x⁻¹ :=
  .and3 measurable_inv lo⁻¹ (S.supp.mono fun _ hx =>
    ⟨inv_nonneg.2 (hlo.le.trans hx.1), inv_anti₀ hlo hx.1⟩)

theorem subInner_eq_gt_inv {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : And2 S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    subInner_One X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (eq63 X (S.J.I ψ) - eq63 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2 ≤
      (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h6 : 0 < t := hlo.trans_le ht.1
  have hz := S.and_eq_gt_inv hlo
  let c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp only [c, NNReal.coe_inv, Real.coe_toNNReal _ (mul_pos hp h6).le]
  have hr := (and_aux (n := S.n) (p := p) t).smul c
  have h8 : (fun x => c * aux29 p t x) ≤ᵐ[S.n] fun x => x⁻¹ := S.supp.mono fun x hx => by
    have hx0 := hlo.trans_le hx.1
    simp only [aux29, hc]
    split_ifs with h
    · rw [mul_inv_rev, inv_mul_cancel_right₀ hp.ne']
      exact inv_anti₀ hx0 h
    · rw [mul_one]
      exact inv_anti₀ hx0 (hx.2.trans (mul_le_mul_of_nonneg_left ht.1 hp.le))
  have hle := (S.upper t ht.1).smul c
  rw [VecImpCovec.smul_eq_mul_smul, inv_mul_cancel₀ (Real.toNNReal_pos.2 (mul_pos hp h6)).ne', VecImpCovec.one_ge_zero_smul] at hle
  obtain ⟨D, hD⟩ := hle.congr (eqv4 (S.J.eqv_smul c (and_aux t) hr (.of_forall fun _ => rfl))) (eqv10 X)
  have hC := S.J.aux402 hr (hz.aux36 hr h8) hz (.of_forall fun x => by ring)
  have h := subInner_le_sub_div hD hC (S.base hz).symm (S.J.compat hr hψ) (S.base hψ).symm (S.J.compat hz hψ)
  rw [S.J.inner_ (hz.aux36 hr h8) hψ] at h
  refine (sub_le_iff_le_add'.2 h).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((hz.aux36 hr h8).integrable_eq_gt_mul2 hψ) (hψ.integrable7.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [aux29, ite_eq_left h₅, hc, mul_inv_rev, inv_mul_cancel_right₀ hp.ne', inv_sub_inv hx0.ne' h6.ne',
    inv_mul_eq_div]
  refine div_le_div₀ (by linarith) (by linarith) (by positivity) ?_
  rw [sq]
  exact mul_le_mul h₂.1 ht.1 hlo.le hx0.le

theorem eq_gt_inv : Le (S.J.I fun x => x⁻¹) X := by
  have hz := S.and_eq_gt_inv hlo
  refine aux315 (S.base hz) (sub_nonpos.1 (le_zero2 (le_mul7 hlo) one_pos S.supp
    (fun ψ => subInner_One X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (eq63 X (S.J.I ψ) - eq63 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => ?_) (fun δ _ t ht ψ hψ hs => S.subInner_eq_gt_inv hlo ht hψ hs) hz))
  have hs := S.J.aux402 hφ hψ hχ (.of_forall h)
  have h₁ := subInner_le_subInner_add2 hs X (S.J.I fun x => x⁻¹)
  have h₂ := eq_add13 hs (S.base hφ) (S.base hψ)
  have h₃ := eq_add13 hs (S.J.compat hφ hz) (S.J.compat hψ hz)
  linarith

omit hlo in
theorem mul_le_aux {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : ZeroAndZero X W) (h : ZeroAndZero (S.J.I (aux29 p s)) W) :
    s * eq63 X W ≤ eq63 (S.J.I (aux29 p s)) W := by
  have := (S.lower s hs).le246 (zeroAnd_smul hX _) h
  rwa [smul_eq_mul10, Real.coe_toNNReal _ h0] at this

theorem sub_eq_gt_inv {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : And2 S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    eq63 X (S.J.I ψ) - eq63 (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hz := S.and_eq_gt_inv hlo
  have hs0 : lo / 2 < t - δ := by linarith [hδ.2, ht.1]
  have hs1 : 0 < t - δ := by linarith
  have h₁ := S.mul_le_aux hs1.le (by linarith [hδ.1, ht.2]) (S.base hψ).symm (S.J.compat (and_aux _) hψ)
  rw [← le_inv_mul_iff₀ hs1, S.J.inner_ (and_aux _) hψ, ← integral_const_mul] at h₁
  have i₁ := ((and_aux (n := S.n) (p := p) (t - δ)).integrable_eq_gt_mul2 hψ).const_mul (t - δ)⁻¹
  refine (sub_le_sub_right h₁ _).trans ?_
  rw [S.J.inner_ hz hψ, ← integral_sub i₁ (hz.integrable_eq_gt_mul2 hψ), ← integral_const_mul]
  refine integral_mono_ae (i₁.sub (hz.integrable_eq_gt_mul2 hψ)) (hψ.integrable7.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [aux29, ite_eq_right h₄.not_ge, one_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  rw [inv_sub_inv hs1.ne' hx0.ne', inv_mul_eq_div]
  exact div_le_div₀ hδ.1.le (by linarith) (by positivity) (mul_le_mul hs0.le h₂.1 hlo.le hs1.le)

theorem eqv_eq_gt_inv : Eqv (S.J.I fun x => x⁻¹) X := by
  have hz := S.and_eq_gt_inv hlo
  have a₁ : And2 S.n fun _ => 1 := .const zero_le_one
  have h₁ := le_zero2 (le_mul7 hlo) (half_pos hlo) S.supp
    (fun ψ => eq63 X (S.J.I ψ) - eq63 (S.J.I fun x => x⁻¹) (S.J.I ψ)) (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.aux402 hφ hψ hχ (.of_forall h)
      have h₂ := eq_add13 hs (S.base hφ) (S.base hψ)
      have h₃ := eq_add13 hs (S.J.compat hφ hz) (S.J.compat hψ hz)
      linarith) (fun δ hδ t ht ψ hψ hs => S.sub_eq_gt_inv hlo hδ ht hψ hs) a₁
  obtain ⟨O, hO⟩ := S.eq_gt_inv hlo
  have h6 : ∀ {ψ}, And2 S.n ψ → ZeroAndZero O (S.J.I ψ) := fun hψ => hO.zeroAnd14 (S.J.compat hz hψ) (S.base hψ).symm
  have h₂ := hO.eq63 (S.J.compat hz a₁) (h6 a₁)
  have h₃ := S.mul_le_aux (half_pos hlo).le ((half_le_self hlo.le).trans (le_mul7 hlo)) (zeroAnd9 hO)
    (h6 (and_aux _)).symm
  have h₄ : Eqv (S.J.I (aux29 p (lo / 2))) (S.J.I fun _ => 1) := S.J.eqv2 a₁ (and_aux _) (S.supp.mono fun x hx => by
    rw [aux29, ite_eq_right ((half_lt_self hlo).trans_le hx.1).not_ge])
  rw [eq377 h₄ (eqv10 O), eq535 (S.J.I _) O] at h₃
  have h₅ : eq63 X O ≤ 0 := by
    by_contra h
    linarith [mul_pos (half_pos hlo) (not_le.1 h)]
  have h₆ := hO.eq63 hO.1 (zeroAnd13 O)
  have h₇ := eqv_zero_ge_zero (h6 hz) (by linarith [hO.1.zero_le58])
  exact eqv7 (zero_ge_zero_smul2 (zeroAnd13 _)) (aux378 hO (eqv10 _) h₇ (eqv10 _))

end CoreLib.ModP.NSEq20.Spec
