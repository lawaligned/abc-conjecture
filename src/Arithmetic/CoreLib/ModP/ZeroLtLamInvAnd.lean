module

public import Arithmetic.CoreLib.ModP.DependsOnRVPushforwardDef
public import Arithmetic.CoreLib.ModP.DistGeZeroEqGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.FintypeZeroIsValidImp
open MetricCone

theorem dist_smul_le_dist {X : Type} [MetricSpace X] [MulAction Ren X] [IsIsometricSMul Ren X] (g : Ren) (x y : X) :
    dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, _root_.dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : FieldSystem K} {ι Δ : Type} [Fintype ι]

def Pred54 (L : ValLatticeTotalOfEq W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : Omega → Δ) (z : ι → W.M.F) (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : Omega → Γ) (x field112 : ι → W.M.F) (x₀ : W.M.F) (χ : RFiltration L.S) (g : Ren) (δ : ℝ),
    IsUniform E → Indep E Z → (∀ i, InPolar (x i) ∧ DependsOnRV E (x i) ∧ StepSubEq (field112 i) R ∧ dist (field112 i) (x i) ≤ τ) → InPolar x₀ →
    DependsOnRV E x₀ → StepSubEq χ R → L.integralStepTheorem χ ≠ ∞ → ϑ * (L.integralStepTheorem χ).toReal ≤ 1 → (∀ i, dist (L.pushforwardDefRFiltration (ν i) χ) (x i) ≤ 3) →
    dist (L.pushforwardDefRFiltration 0 χ) x₀ ≤ 3 → (∀ i, dist (g • (field112 i ⊞₂ z i)) (field112 i ⊞₂ z i) ≤ δ) →
    dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

theorem zero_lt_lamInv_and : ∀ᶠ s : Sc in abs5, 0 < s.lamInvPow 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.lamInvPow 16 := by
  filter_upwards [le_lam 1, mul_lam_pow_le 4 21] with s hl tendstoAtTop
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.lamInvPow; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.lamInvPow 16 := by rw [Sc.lamInvPow, inv_pow]; field_simp; ring

theorem pred_lamInv_lam_pow : ∀ᶠ s : Sc in abs5, ∀ {K : Type} [Field K] [Infinite K] (W : FieldSystem K) [W.IsDense]
    (L : ValLatticeTotalOfEq W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : Omega → Δ)
    (z : ι → W.M.F) (r3 : RFiltration L.S), Pred16 ν s.J⁻¹ → (∀ i, DependsOnRV Z (z i) ∧ StepSubEq (z i) (s.lam ^ 5) ∧ nrm (z i) ≤ m) →
    L.NeAndNe ν (s.lamInvPow 16) z r3 → StepSubEq r3 (s.lam ^ 5) →
    Pred54 L ν (s.lamInvPow 16) (s.lam ^ 5) (s.lamInvPow 17) (20 * √(m + 1)) Z z (L.pushforwardDefRFiltration 0 r3) := by
  filter_upwards [split 16, zero_lt_lamInv_and, le_lam 1] with s hs ⟨h6, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z r3 hν hz h₀ r₀
    Γ _ E x field112 x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg imp2 dist_le_mul5 hg
  have hm : 0 ≤ m := (zero_le_nrm _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, StepSubEq (field112 i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.aux291 hν h6 (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x field112 z x₀ 0 χ r3 ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg imp2 dist_le_mul5 h₀ r₀ h r
  have close' : dist (L.pushforwardDefRFiltration 0 ξ) (x₀ ⊞₂ L.pushforwardDefRFiltration 0 r3) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := dist_smul_pushforwardDef_field L h6.le g h h hg ⟨_, _, hν, h6, by positivity, hπ, range⟩ 0
  linarith [dist_smul_le_dist g (x₀ ⊞₂ L.pushforwardDefRFiltration 0 r3) (L.pushforwardDefRFiltration 0 ξ), dist_comm (L.pushforwardDefRFiltration 0 ξ) (x₀ ⊞₂ L.pushforwardDefRFiltration 0 r3)]

end CoreLib.ModP.FintypeZeroIsValidImp
