import Arithmetic.ExplicitBounds.NSEqGtImp.GlobalSystem4
import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInAux
import Arithmetic.CoreLib.ProjLine.TheoremImpStep

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSEqGtImp
open CoreLib CoreLib.NSAbsFinEq MetricCone

theorem globalSystem11 : GlobalSystemDegreeFnFinsetPrimesFinset := by
  intro _ _ _ S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP x2 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP x2
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem pred25 (hR : NSEqGtExists.GlobalSystemAndGlobalSystem2) : Pred47 := by
  intro A d _ S I Φ a a' μ hΦ ha ha' hμ x2 j
  have c0 : 0 ≤ S.field105 := S.structField.nonneg
  have h6 : 0 ≤ S.field105 * (S.field9 : ℝ) ^ 2 := by positivity
  have h8 : 0 ≤ S.sqrtMulField := Real.sqrt_nonneg _
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have h9 : √2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m x3 ly hD hρ h10 _ _ _
    simp only [pow_zero, one_mul] at hρ h10
    have h1 := hΦ.le y ⟨x3, ly.mono hρ, by linarith⟩
    have h2 : 0 ≤ a' * nrm y.average2 := mul_nonneg ha' (zero_le_nrm _)
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D e m x3 ly hD hρ h10 hsym he hm
    have hD0 := d.zero_le2 x3
    have h11 : ρ ≤ S.field9 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h14 : 2 ^ j * (2 * ρ) ≤ S.field9 := by rwa [← mul_assoc, ← pow_succ]
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [pow_succ] at h10
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.mulThresholdAdd := mul_nonneg (Nat.cast_nonneg j) x2
    have h15 : D + 2 * S.field105 * (S.field9 : ℝ) ^ 2 ≤ S.threshold := by nlinarith
    have low : S.Pred65 y := ⟨x3, ly.mono h11, by linarith⟩
    obtain ⟨g, hoff, hnorm, x4⟩ := globalSystem31 hR S I y e m low hsym he (by linarith)
    have fg : A.RangeStepFinite (g • y) := x3.eqEq9 g
    have dimOf : ProjLine.IntegralIn (g • y) S.field9 := NSAbsDivLam.integralIn_eqEq (ly.mono h11) g
    have Dg : d.D (g • y) = d.D y := d.eqEq_eq5 g x3
    have p3 : S.Pred65 (g • y) := ⟨fg, dimOf, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low p3
    have hi := hΦ.inv g y hoff low
    have i1 : ProjLine.IntegralIn (y ⊞₂ g • y) (2 * ρ) := by
      rw [two_mul]; exact ly.box (NSAbsDivLam.integralIn_eqEq ly g)
    have x5 := NSAbsDivLam.le_add_mul_pow2 d c0 S.structField.box S.oneLeField x3 fg (ly.mono
        h11) dimOf
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.field105 * (S.field9 : ℝ) ^ 2) (2 *
        e + S.sqrtMulField)
      (m + S.mulThresholdAdd) (x3.box fg) i1 (by linarith) h14 (by linarith) x4 (by linarith)
      (by linarith)
    have hT : a / √2 ^ (j + 1) * √2 = a / √2 ^ j := by
      rw [pow_succ]; field_simp
    have h16 : a / √2 ^ j ≤ a := div_le_self ha (one_le_pow₀ hs1)
    have h17 : 0 ≤ a / √2 ^ j := by positivity
    set t := a / √2 ^ j
    set T := a / √2 ^ (j + 1)
    set s := √2
    set Y := nrm y.average2
    set Z := nrm (y ⊞₂ g • y).average2
    have hY : 0 ≤ Y := zero_le_nrm _
    have h18 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hc : 0 ≤ 4 * e + S.sqrtMulField := by linarith
    have h19 : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.sqrtMulField)) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have h20 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * h18
    have field103 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 hY) ha'
    have h22 : t * (4 * e + S.sqrtMulField) ≤ a * (4 * e + S.sqrtMulField) :=
        mul_le_mul_of_nonneg_right h16 hc
    have h24 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.sqrtMulField) := by positivity
    nlinarith

end ExplicitBounds2.NSEqGtImp
