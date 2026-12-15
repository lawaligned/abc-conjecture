import Arithmetic.ExplicitBounds.NSEqGtExists.SumMulEqMin
import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInCardMulAnd
import Arithmetic.CoreLib.NSAbsFinEq.OneDivLeLog

namespace ExplicitBounds2.NSEqGtExists

open CoreLib CoreLib.NSAbsFinEq MetricCone

def GlobalSystemDegreeFnFinsetPrimesImp : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) (y y' : A.M.F), S.Pred65 y → S.Pred65 y' →
    S.ExistsFinsetPrimesCardLe S.mulThresholdAdd fun P => A.along P y y' ≤ S.η ∧
      dist (A.pushforwardEqRes P (y ⊞₂ y')) (A.pushforwardEqRes P y ⊞₂ A.pushforwardEqRes P y') ≤ S.sqrtMulField ∧
      dist y y' ≤ dist (A.pushforwardEqRes P y) (A.pushforwardEqRes P y') + S.sqrtMulField ∧
      inner_ (A.pushforwardEqRes P y) (A.pushforwardEqRes P y') ≤ inner_ y y' + S.sqrtMulField ^ 2 / 2

theorem globalSystem89 : GlobalSystemDegreeFnFinsetPrimesImp := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨x2, ly, x3⟩ := hy
  obtain ⟨x4, x5, x6⟩ := hy'
  set B : Finset Nat.Primes := S.fn268.filter fun P => S.η < A.along P y y'
  have hsum := NSEq21.add_sum_mem_along d S.structField S.oneLeField x2 x4 ly x5 B
  have hD0 := d.zero_le2 (x2.box x4)
  have hη := S.zeroLt9
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.along P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := ExistsFinsetPrimesCardLe.one_div_le_log P.2
    nlinarith
  refine ⟨B, ?_, fun P hP x7 => ?_⟩
  · unfold FinsetPrimesMem.mulThresholdAdd
    rw [le_div_iff₀ hη]
    nlinarith
  have hc : A.along P y y' ≤ S.η := not_lt.1 fun h => x7 (Finset.mem_filter.2 ⟨hP, h⟩)
  obtain ⟨h1, h2⟩ := d.dist_pushforwardEq_pow_le one_pos x2 x4 (stepEq_one_iff_integralIn.2 ly) (stepEq_one_iff_integralIn.2 x5) P
  have c0 := GlobalSystem.zero_le_along P y y'
  have h6 : 0 ≤ 8 * (S.field9 : ℝ) * S.η := by positivity
  have h8 : S.sqrtMulField ^ 2 = 8 * (S.field9 : ℝ) * S.η := Real.sq_sqrt h6
  have h9 : 0 ≤ S.sqrtMulField := Real.sqrt_nonneg _
  have key : 8 * (S.field9 : ℝ) * A.along P y y' ≤ 8 * (S.field9 : ℝ) * S.η := by gcongr
  simp only [MetricCone.inner_, GlobalSystem.nrm_pushforwardEq_eq_nrm] at h2
  have d0 := dist_nonneg (x := A.pushforwardEqRes P y) (y := A.pushforwardEqRes P y')
  refine ⟨hc, Real.le_sqrt_of_sq_le (h1.trans key), ?_, ?_⟩
  · have hsq : dist y y' ^ 2 ≤ dist (A.pushforwardEqRes P y) (A.pushforwardEqRes P y') ^ 2 + S.sqrtMulField ^ 2 :=
      by nlinarith
    nlinarith [mul_nonneg d0 h9]
  · simp only [MetricCone.inner_, GlobalSystem.nrm_pushforwardEq_eq_nrm]
    nlinarith

end ExplicitBounds2.NSEqGtExists
