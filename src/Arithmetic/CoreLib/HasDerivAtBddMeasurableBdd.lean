module

public import Arithmetic.CoreLib.MeasurableIntIntegrable

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace CoreLib

structure MeasurableBddExists (F : ℝ → ℝ) : Prop where
  field91 : Measurable F
  bdd : ∃ B, ∀ x, |F x| ≤ B

structure HasDerivAtBddMeasurableBdd (f f' : ℝ → ℝ) (L : ℝ) : Prop where
  field2 : ∀ x, HasDerivAt f (f' x) x
  bdd : MeasurableBddExists f
  measurableBdd : MeasurableBddExists f'
  subLe : ∀ x y, |f' x - f' y| ≤ L * |x - y|

section Test
variable {f f' F : ℝ → ℝ} {L : ℝ}

theorem MeasurableBddExists.rescaleBy (h : MeasurableBddExists F) (a u : ℝ) : MeasurableBddExists fun x => a * F (u * x) := by
  obtain ⟨field91, B, hB⟩ := h
  exact ⟨by fun_prop, |a| * B, fun x => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg a))⟩

theorem MeasurableBddExists.integrable_eq_gt_mul2 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} (h : MeasurableBddExists F) {X V : Ω → ℝ}
    (hX : Integrable X ν) (hV : Measurable V) : Integrable (fun ω => X ω * F (V ω)) ν := by
  obtain ⟨field91, B, hB⟩ := h
  exact hX.mul_bdd (c := B) (field91.comp hV).aestronglyMeasurable (ae_of_all _ fun ω => hB _)

theorem MeasurableBddExists.integrable7 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] (h : MeasurableBddExists F)
    {V : Ω → ℝ} (hV : Measurable V) : Integrable (fun ω => F (V ω)) ν := by
  simpa using h.integrable_eq_gt_mul2 (integrable_const 1) hV

theorem HasDerivAtBddMeasurableBdd.zero_le29 (h : HasDerivAtBddMeasurableBdd f f' L) : 0 ≤ L := by
  simpa using (abs_nonneg _).trans (h.subLe 1 0)

theorem HasDerivAtBddMeasurableBdd.rescaleBy (h : HasDerivAtBddMeasurableBdd f f' L) (u : ℝ) :
    HasDerivAtBddMeasurableBdd (fun x => f (u * x)) (fun x => u * f' (u * x)) (u ^ 2 * L) where
  field2 x := mul_comm (f' (u * x)) u ▸ (h.field2 (u * x)).comp x (hasDerivAt_const_mul u)
  bdd := by simpa using h.bdd.rescaleBy 1 u
  measurableBdd := h.measurableBdd.rescaleBy u u
  subLe x y := by
    rw [← mul_sub, abs_mul, ← sq_abs u]
    refine (mul_le_mul_of_nonneg_left (h.subLe _ _) (abs_nonneg u)).trans_eq ?_
    rw [← mul_sub, abs_mul]
    ring

theorem hasDeriv_sin_cos_one : HasDerivAtBddMeasurableBdd Real.sin Real.cos 1 :=
  ⟨Real.hasDerivAt_sin, ⟨by fun_prop, 1, Real.abs_sin_le_one⟩, ⟨by fun_prop, 1, Real.abs_cos_le_one⟩,
    fun x y => by simpa using Real.abs_cos_sub_cos_le x y⟩

theorem hasDeriv_cos_eq_gt : HasDerivAtBddMeasurableBdd Real.cos (fun x => -Real.sin x) 1 :=
  ⟨Real.hasDerivAt_cos, ⟨by fun_prop, 1, Real.abs_cos_le_one⟩,
    ⟨by fun_prop, 1, fun x => by simpa using Real.abs_sin_le_one x⟩,
    fun x y => by simpa [neg_add_eq_sub, abs_sub_comm y x] using Real.abs_sin_sub_sin_le y x⟩

theorem HasDerivAtBddMeasurableBdd.mul_mul (h : HasDerivAtBddMeasurableBdd f f' L) (v x : ℝ) : |f (v + x) - f v - x * f' v| ≤ L * x ^ 2 := by
  have field2 : ∀ y ∈ uIcc v (v + x), HasDerivWithinAt (fun y => f y - y * f' v) (f' y - f' v) (uIcc v (v + x)) y :=
    fun y _ => ((h.field2 y).sub (hasDerivAt_mul_const (f' v))).hasDerivWithinAt
  have small : ∀ y ∈ uIcc v (v + x), ‖f' y - f' v‖ ≤ L * |x| := fun y hy =>
    (h.subLe y v).trans (mul_le_mul_of_nonneg_left (by simpa using abs_sub_left_of_mem_uIcc hy) h.zero_le29)
  have := (convex_uIcc v (v + x)).norm_image_sub_le_of_norm_hasDerivWithin_le field2 small left_mem_uIcc right_mem_uIcc
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at this
  convert this using 2
  ring
end Test

section Sum
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {f f' : ℝ → ℝ} {L : ℝ}

theorem HasDerivAtBddMeasurableBdd.aux123 (h : HasDerivAtBddMeasurableBdd f f' L) {X V : Ω → ℝ} (hX : MeasurableIntIntegrable ν X) (hV : Measurable V) {c : ℝ} (hc : 0 ≤ c)
    (eq51 : ∫ ω, X ω * f (V ω) ∂ν = 0) (var : ∫ ω, X ω ^ 2 * f' (V ω) ∂ν = c * ∫ ω, f' (V ω) ∂ν) :
    |∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν| ≤ L * (∫ ω, |X ω| ^ 3 ∂ν + c * ∫ ω, |X ω| ∂ν) := by
  have hU : Measurable fun ω => V ω + X ω := hV.add hX.field91
  have i₁ := h.bdd.integrable_eq_gt_mul2 hX.integrable7 hU
  have i₂ := h.bdd.integrable_eq_gt_mul2 hX.integrable7 hV
  have i₃ := h.measurableBdd.integrable_eq_gt_mul2 (hX.pow 2).integrable7 hV
  have i₄ := (h.measurableBdd.integrable7 (ν := ν) hU).const_mul c
  have i₅ := (h.measurableBdd.integrable7 (ν := ν) hV).const_mul c
  have i₆ := hX.integrable7.abs.const_mul c
  have split : ∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν =
      ∫ ω, (X ω * f (V ω + X ω) - X ω * f (V ω) - X ω ^ 2 * f' (V ω)) + (c * f' (V ω) - c * f' (V ω + X ω)) ∂ν := by
    rw [integral_add (((i₁.sub' i₂)).sub' i₃) (i₅.sub' i₄), integral_sub (i₁.sub' i₂) i₃,
      integral_sub i₁ i₂, integral_sub i₅ i₄, eq51, var, integral_const_mul, integral_const_mul]
    ring
  rw [split, ← integral_const_mul, ← integral_add (hX.int 3) i₆, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((hX.int 3).add i₆).const_mul L) (ae_of_all _ fun ω => ?_)
  have taylor := mul_le_mul_of_nonneg_left (h.mul_mul (V ω) (X ω)) (abs_nonneg (X ω))
  have subLe := mul_le_mul_of_nonneg_left (h.subLe (V ω) (V ω + X ω)) hc
  rw [sub_add_cancel_left, abs_neg, ← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc, mul_sub] at subLe
  rw [← abs_mul, ← sq_abs (X ω)] at taylor
  refine (norm_add_le _ _).trans ((add_le_add (le_of_eq_of_le ?_ taylor) subLe).trans_eq (by ring))
  rw [Real.norm_eq_abs]
  congr 1
  ring

theorem HasDerivAtBddMeasurableBdd.sum_le7 (h : HasDerivAtBddMeasurableBdd f f' L) {J : Type*} [Fintype J] {X : J → Ω → ℝ} (hX : ∀ j, MeasurableIntIntegrable ν (X j))
    {c : J → ℝ} (hc : ∀ j, 0 ≤ c j) (eq51 : ∀ j, ∫ ω, X j ω * f (∑ i, X i ω - X j ω) ∂ν = 0)
    (var : ∀ j, ∫ ω, X j ω ^ 2 * f' (∑ i, X i ω - X j ω) ∂ν = c j * ∫ ω, f' (∑ i, X i ω - X j ω) ∂ν) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, c j) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ ω, |X j ω| ^ 3 ∂ν + c j * ∫ ω, |X j ω| ∂ν) := by
  have hU : MeasurableIntIntegrable ν fun ω => ∑ i, X i ω := .aux16 _ fun j _ => hX j
  have split : ∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν = ∑ j, ∫ ω, X j ω * f (∑ i, X i ω) ∂ν := by
    rw [← integral_finsetSum _ fun j _ => h.bdd.integrable_eq_gt_mul2 (hX j).integrable7 hU.field91]
    simp only [Finset.sum_mul]
  rw [split, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa only [sub_add_cancel] using h.aux123 (hX j) (hU.aux36 (hX j)).field91 (hc j) (eq51 j) (var j)
end Sum

section Char
open Complex
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}

omit [IsProbabilityMeasure μ] in
private theorem integral_mul_exp_mul_eq_integral_mul {g : ℝ → ℝ} (hg : Integrable g μ) (s : ℝ) : ∫ x, g x * exp (s * x * I) ∂μ =
    (∫ x, g x * Real.cos (s * x) ∂μ : ℝ) + (∫ x, g x * Real.sin (s * x) ∂μ : ℝ) * I := by
  have i₁ : Integrable (fun x => ((g x * Real.cos (s * x) : ℝ) : ℂ)) μ :=
    ((hasDeriv_cos_eq_gt.rescaleBy s).bdd.integrable_eq_gt_mul2 hg measurable_id').ofReal
  have i₂ : Integrable (fun x => ((g x * Real.sin (s * x) : ℝ) : ℂ)) μ :=
    ((hasDeriv_sin_cos_one.rescaleBy s).bdd.integrable_eq_gt_mul2 hg measurable_id').ofReal
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add i₁ (i₂.mul_const I)]
  congr 1
  ext x
  rw [exp_mul_I]
  simp
  ring

private theorem hasDerivAt_charFun_sub_mul (int : Integrable id μ)
    (h6 : ∀ f f' L, HasDerivAtBddMeasurableBdd f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) (s : ℝ) :
    HasDerivAt (charFun μ) (-(c * s) * charFun μ s) s := by
  have lp : MemLp id (1 : ℕ) μ := by simpa using memLp_one_iff_integrable.2 int
  have field2 := ((contDiff_charFun lp).differentiable (by simp) s).hasDerivAt
  have val := iteratedDeriv_charFun (t := s) lp
  have char := integral_mul_exp_mul_eq_integral_mul (μ := μ) (integrable_const 1) s
  have sumFinMulTheoremZero := integral_mul_exp_mul_eq_integral_mul int s
  have cos := h6 _ _ _ (hasDeriv_cos_eq_gt.rescaleBy s)
  have sin := h6 _ _ _ (hasDeriv_sin_cos_one.rescaleBy s)
  simp only [iteratedDeriv_one, pow_one] at val
  simp only [ofReal_one, one_mul, ← charFun_apply_real] at char
  simp only [id] at sumFinMulTheoremZero
  rw [integral_const_mul, integral_neg] at cos
  rw [integral_const_mul] at sin
  rw [val, sumFinMulTheoremZero, cos, sin] at field2
  convert field2 using 1
  rw [char]
  push_cast
  linear_combination -(c * s * (∫ x, Real.cos (s * x) ∂μ : ℝ)) * I_mul_I

theorem eq_gaussianReal_zero (int : Integrable id μ)
    (h6 : ∀ f f' L, HasDerivAtBddMeasurableBdd f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) : μ = gaussianReal 0 c := by
  have factor : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (c * s ^ 2 / 2)) (exp (c * s ^ 2 / 2) * (c * s)) s := fun s => by
    have := ((((hasDerivAt_pow 2 (s : ℂ)).const_mul (c : ℂ)).div_const 2).cexp).comp_ofReal
    convert this using 1
    simp
    ring
  have flat : ∀ s : ℝ, HasDerivAt (fun s : ℝ => charFun μ s * exp (c * s ^ 2 / 2)) 0 s := fun s => by
    convert (hasDerivAt_charFun_sub_mul int h6 s).mul (factor s) using 1
    ring
  refine Measure.ext_of_charFun (funext fun s => ?_)
  have const := is_const_of_deriv_eq_zero (fun s => (flat s).differentiableAt) (fun s => (flat s).deriv) s 0
  simp only [charFun_zero, probReal_univ, ofReal_one, ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, exp_zero, mul_one] at const
  rw [charFun_gaussianReal, eq_inv_of_mul_eq_one_left const, ← exp_neg]
  simp
end Char

end CoreLib
