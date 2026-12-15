module

public import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
public import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul
public import Arithmetic.CoreLib.RFiltration.AverageEqZero

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace NSDivMulPow

section Lattice
variable {L : Type} [ValLattice L] {δ : ℝ}

def oneDivGe2 (hδ : 0 < δ) (w : RFiltration L) : RFiltration L := ((1 / 2 : ℝ≥0) • w).aux26 δ 0 hδ
def oneDivGeZeroSmul (hδ : 0 < δ) (w : RFiltration L) : RFiltration L := (((1 / 2 : ℝ≥0) • w).aux30 (δ / 2)).aux26 δ 0 hδ

theorem oneDiv_step_eq_step (hδ : 0 < δ) (w : RFiltration L) (a : ℝ) :
    (oneDivGe2 hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [oneDivGe2, RFiltration.aux_step_eq_step_add_mul_sub, RFiltration.smul_step_step (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem oneDiv_step_eq_step_mul_div_sub (hδ : 0 < δ) (w : RFiltration L) (a : ℝ) :
    (oneDivGeZeroSmul hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [oneDivGeZeroSmul, RFiltration.aux_step_eq_step_add_mul_sub, RFiltration.aux_step_eq_step_sub, RFiltration.smul_step_step (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem mul_div_eq (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]

theorem stepEq_mul (hδ : 0 < δ) {r : ℕ} {w y : RFiltration L} (hw : StepEqStep w δ (r * δ + r * δ)) {j : ℤ} (h₀ : 0 ≤ j)
    (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) : StepEqStep y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => by rw [hy, hy, mul_comm δ, mul_div_eq hδ], ?_, fun a ha => ?_⟩
  · rw [hy, show -(r * δ) = ((-r : ℤ) : ℝ) * δ by push_cast; ring, mul_div_eq hδ, eq_top_iff, ← hw.2.1]
    refine w.anti ?_
    push_cast
    nlinarith
  · have lt : (r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rw [lt_div_iff₀ hδ]; exact_mod_cast ha)
    have le : (r : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast lt
    rw [hy]
    refine hw.2.2 _ ?_
    push_cast
    nlinarith

theorem stepEq_oneDiv_mul2 (hδ : 0 < δ) {r : ℕ} {w : RFiltration L} (hw : StepEqStep w δ (r * δ + r * δ)) :
    StepEqStep (oneDivGe2 hδ w) δ (r * δ) :=
  stepEq_mul hδ hw le_rfl zero_le_one fun a => by rw [oneDiv_step_eq_step, sub_zero]

theorem stepEq_oneDiv_mul (hδ : 0 < δ) {r : ℕ} {w : RFiltration L} (hw : StepEqStep w δ (r * δ + r * δ)) :
    StepEqStep (oneDivGeZeroSmul hδ w) δ (r * δ) :=
  stepEq_mul hδ hw zero_le_one le_rfl (oneDiv_step_eq_step_mul_div_sub hδ w)

theorem sum_mem_ioc_sub (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ)) (fun i => i % 2 = 0)]
  congr 1
  · refine Finset.sum_bij' (fun i _ => 2 * i) (fun i _ => i / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega
  · refine Finset.sum_bij' (fun i _ => 2 * i - 1) (fun i _ => (i + 1) / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega

theorem integral_oneDiv_step_add (hδ : 0 < δ) {r : ℕ} {w : RFiltration L} (hw : StepEqStep w δ (r * δ + r * δ)) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((oneDivGe2 hδ w).step a)) + ∫ a, χ ((oneDivGeZeroSmul hδ w).step a) = ∫ a, χ (w.step a) := by
  rw [(stepEq_oneDiv_mul2 hδ hw).integral_eq hδ χ h₀ h₁ le_rfl, (stepEq_oneDiv_mul hδ hw).integral_eq hδ χ h₀ h₁ le_rfl,
    hw.integral_eq hδ χ h₀ h₁ (r := 2 * r) (by push_cast; linarith), ← mul_add,
    ← sum_mem_ioc_sub (fun i => χ (w.step (i * δ))) r]
  simp only [oneDiv_step_eq_step, oneDiv_step_eq_step_mul_div_sub, mul_div_eq hδ]

theorem one_div_ge_zero (y z : RFiltration L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]

variable (hm : totalOf L = 1)
include hm

theorem nrm_aux_zero_average (hδ : 0 < δ) (x : RFiltration L) : nrm (x.aux26 δ 0 hδ).average2 ≤ nrm x.average2 + δ := by
  have imp2 := (RFiltration.dist_average_le_dist_average hm _ _).trans (RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) hδ x)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at imp2
  linarith [dist_triangle (x.aux26 δ 0 hδ).average2 x.average2 0, show nrm x.average2 = dist x.average2 0 from rfl,
    show nrm (x.aux26 δ 0 hδ).average2 = dist (x.aux26 δ 0 hδ).average2 0 from rfl]

theorem nrm_average_le2 {y : RFiltration L} {R : ℝ} (hR : 0 ≤ R) (hy : StepEqStep y δ R) : nrm y.average2 ≤ R := by
  have := RFiltration.nrm_pow_le_pow hy.2.1 hy.2.2
  rw [hm, mul_one] at this
  exact (RFiltration.nrm_average_le hm y).trans (abs_le_of_sq_le_sq' this hR).2

theorem nrm_average_pow_le {y z u : RFiltration L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R)
    (hu : nrm u.average2 ≤ nrm (mid y z).average2 + δ) :
    nrm u.average2 ^ 2 ≤ (nrm y.average2 ^ 2 + nrm z.average2 ^ 2) / 2 - dist y.average2 z.average2 ^ 2 / 4 + 3 * R * δ := by
  have h6 : 0 ≤ R := hδ.le.trans hR
  have cn := RFiltration.nrm_mid_average_pow hm y z
  have ry := pow_le_pow_left₀ (zero_le_nrm _) (nrm_average_le2 hm h6 hy) 2
  have x2 := pow_le_pow_left₀ (zero_le_nrm _) (nrm_average_le2 hm h6 hz) 2
  have leAddOne : nrm (mid y z).average2 ≤ R :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (dist y.average2 z.average2)]) h6).2
  have := pow_le_pow_left₀ (zero_le_nrm _) hu 2
  nlinarith

theorem nrm_oneDiv_average_le_nrm_mid_average (hδ : 0 < δ) (y z : RFiltration L) : nrm (oneDivGe2 hδ (y ⊞₂ z)).average2 ≤ nrm (mid y z).average2 + δ := by
  rw [oneDivGe2, one_div_ge_zero]; exact nrm_aux_zero_average hm hδ _

theorem nrm_oneDiv_average_le (hδ : 0 < δ) (y z : RFiltration L) : nrm (oneDivGeZeroSmul hδ (y ⊞₂ z)).average2 ≤ nrm (mid y z).average2 + δ := by
  rw [oneDivGeZeroSmul, one_div_ge_zero, ← RFiltration.aux_average_eq_average2 hm (mid y z) (δ / 2)]; exact nrm_aux_zero_average hm hδ _
end Lattice

variable {A : GlobalSystem} (d : DegreeFn A) (ν : A.Struct24)

def Pred59 (A : GlobalSystem) (δ R : ℝ) : Set A.M.F := {y | A.RangeStepFinite y ∧ StepEqStep y δ R}

def fn235 (Λ : ℝ) (y : A.M.F) : ℝ := -d.subSumMem ν y - Λ / 2 * nrm y.average2 ^ 2

theorem totalOf_eq_one (A : GlobalSystem) : totalOf (A.M.Sub Unit) = 1 := A.mass

theorem rangeStep_oneDiv2 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (prodFinAdd : A.RangeStepFinite w) : A.RangeStepFinite (oneDivGe2 hδ w) :=
  (prodFinAdd.smul _).aux26 0 hδ

theorem rangeStep_oneDiv {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (prodFinAdd : A.RangeStepFinite w) : A.RangeStepFinite (oneDivGeZeroSmul hδ w) :=
  ((prodFinAdd.smul _).aux30 _).aux26 0 hδ

theorem subSum_oneDiv_add_subSum {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (prodFinAdd : A.RangeStepFinite w) (hw : StepEqStep w δ (r * δ + r * δ)) :
    d.subSumMem ν (oneDivGe2 hδ w) + d.subSumMem ν (oneDivGeZeroSmul hδ w) = d.subSumMem ν w := by
  rw [d.subSum_eq_sub_integral ν prodFinAdd, d.subSum_eq_sub_integral ν (rangeStep_oneDiv2 hδ prodFinAdd), d.subSum_eq_sub_integral ν (rangeStep_oneDiv hδ prodFinAdd),
    ← integral_oneDiv_step_add hδ hw (d.degAddSum ν) (d.degAdd_bot_sub_eq ν) (d.degAdd_top_sub_eq ν), neg_add]

theorem add_div_add_mul {C δ Λ : ℝ} (hC : d.ZeroLtImp14 C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ} (hr : δ ≤ r * δ)
    {y z : A.M.F} (hy : y ∈ Pred59 A δ (r * δ)) (hz : z ∈ Pred59 A δ (r * δ)) :
    ∃ u ∈ Pred59 A δ (r * δ), (fn235 d ν Λ y + fn235 d ν Λ z) / 2 + Λ * dist y.average2 z.average2 ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ fn235 d ν Λ u := by
  have prodFinAdd := hy.1.box hz.1
  have hw := StepEqStep.box hδ hy.2 hz.2
  have box := d.subSum_le_subSum_add ν hC hδ hr hy.1 hz.1 hy.2 hz.2
  have fn122 := subSum_oneDiv_add_subSum d ν hδ prodFinAdd hw
  have even := mul_le_mul_of_nonneg_left
    (nrm_average_pow_le (totalOf_eq_one A) hδ hr hy.2 hz.2 (nrm_oneDiv_average_le_nrm_mid_average (totalOf_eq_one A) hδ y z)) hΛ
  have odd := mul_le_mul_of_nonneg_left
    (nrm_average_pow_le (totalOf_eq_one A) hδ hr hy.2 hz.2 (nrm_oneDiv_average_le (totalOf_eq_one A) hδ y z)) hΛ
  rcases le_total (d.subSumMem ν (oneDivGe2 hδ (y ⊞₂ z))) (d.subSumMem ν (oneDivGeZeroSmul hδ (y ⊞₂ z))) with le | le
  · refine ⟨_, ⟨rangeStep_oneDiv2 hδ prodFinAdd, stepEq_oneDiv_mul2 hδ hw⟩, ?_⟩
    simp only [fn235]
    linarith
  · refine ⟨_, ⟨rangeStep_oneDiv hδ prodFinAdd, stepEq_oneDiv_mul hδ hw⟩, ?_⟩
    simp only [fn235]
    linarith

end NSDivMulPow
end CoreLib
