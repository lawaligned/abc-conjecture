module

public import Arithmetic.CoreLib.ModP.StepSubEq
public import Arithmetic.CoreLib.RFiltration.InnerConstEqMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace CoreLib.ModP.NSAbsAverageAbs
open MetricCone

variable {L : Type*} [ValLattice L] {x z : RFiltration L} {R ϑ : ℝ} {r : ℕ}

theorem stepSub_zero_rFiltration (hR : 0 ≤ R) : StepSubEq (0 : RFiltration L) R :=
  ⟨RFiltration.const_rFiltration_step_eq_top (neg_nonpos.2 hR), fun _ ha => RFiltration.const_rFiltration_step_eq (hR.trans_lt ha)⟩

theorem nrm_le3 (hL : totalOf L = 1) (hR : 0 ≤ R) (hx : StepSubEq x R) : nrm x ≤ R := by
  have := RFiltration.nrm_pow_le_pow hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2

theorem nrm_indic_le_one (hL : totalOf L = 1) (S : L) : nrm (RFiltration.indic S) ≤ 1 := by
  have := RFiltration.le_totalOf2 S
  rw [hL, ← RFiltration.nrm_indic_pow_eq, ← one_pow 2] at this
  exact (abs_le_of_sq_le_sq' this zero_le_one).2

theorem abs_inner__indic_abs (hL : totalOf L = 1) (S : L) (x : RFiltration L) : |inner_ (RFiltration.indic S) x| ≤ nrm x :=
  (abs_inner__abs_le_nrm_mul_nrm _ _).trans (mul_le_of_le_one_left (zero_le_nrm x) (nrm_indic_le_one hL S))

theorem abs_average_abs_le (hL : totalOf L = 1) (x : RFiltration L) : |x.average| ≤ nrm x := by
  simpa [RFiltration.indic_top_eq_const, RFiltration.inner__const_eq_mul] using abs_inner__indic_abs hL ⊤ x

theorem inner__eq_sub_mul_average_add_mul (h6 : 0 < ϑ) (hz : StepEqStepMulDiv z ϑ (r * ϑ)) (u : RFiltration L) :
    inner_ z u = -(r * ϑ) * u.average + ϑ * ∑ v : Fin (2 * r), inner_ (RFiltration.indic (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  have eqGt21 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * r)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) fun k _ => RFiltration.intervalIntegrable_eq_gt_inner_ z u _ _
  have fn256 : ∀ k : ℕ, ∫ a in ((k : ℝ) - r) * ϑ..(((k + 1 : ℕ) : ℝ) - r) * ϑ, inner_ (RFiltration.indic (z.step a)) u =
      ϑ * inner_ (RFiltration.indic (z.step (((k : ℝ) + 1 - r) * ϑ))) u := fun k => by
    have le : ((k : ℝ) - r) * ϑ ≤ (((k + 1 : ℕ) : ℝ) - r) * ϑ := by push_cast; nlinarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => inner_ (RFiltration.indic (z.step (((k : ℝ) + 1 - r) * ϑ))) u)
      (ae_of_all _ fun a ha => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast; ring
    rw [Set.uIoc_of_le le] at ha
    have ceil : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ h6, div_le_iff₀ h6]
      push_cast at ha ⊢
      exact ⟨by linarith [ha.1], ha.2⟩
    rw [hz.1 a, ceil, mul_comm]
    push_cast
    rfl
  rw [RFiltration.inner__eq_sub_mul (by positivity) hz.2.1 hz.2.2, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ϑ * inner_ (RFiltration.indic (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
    ← Finset.sum_congr rfl fun k _ => fn256 k, eqGt21]
  congr 2 <;> push_cast <;> ring

theorem stepEq_aux_zero_mul (h6 : 0 < ϑ) (hz : StepSubEq z R) (hr : R ≤ r * ϑ) : StepEqStepMulDiv (z.aux26 ϑ 0 h6) ϑ (r * ϑ) := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp [mul_div_cancel_left₀ _ h6.ne']
  · have : -(r * ϑ) / ϑ = ((-r : ℤ) : ℝ) := by push_cast; field_simp
    rw [RFiltration.aux_step_eq_step_add_mul_sub, sub_zero, this, Int.ceil_intCast, eq_top_iff, ← hz.1]
    exact z.anti (by push_cast; linarith)
  · refine hz.2 _ ?_
    have := Int.le_ceil (a / ϑ)
    rw [div_le_iff₀ h6] at this
    rw [sub_zero]
    linarith

end CoreLib.ModP.NSAbsAverageAbs
