module

public import Arithmetic.CoreLib.ModP.DistLeMulAddMulSqrtBinEntropy
import Arithmetic.CoreLib.ModP.DistPushforwardDefPowLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

variable {K : Type} [Field K] [Infinite K] {W : FieldSystem K}

theorem dist_smul_pushforwardDef_field (L : ValLatticeTotalOfEq W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (h6 : 0 ≤ ϑ)
    (g : Ren) {z z' : ι → W.M.F} {ξ field47 : RFiltration L.S} (h : L.NeAndNe ν ϑ z ξ) (h' : L.NeAndNe ν ϑ z' field47) {δ : ℝ}
    (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, Pred16 ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, StepSubEq (z i) R) (c : K) :
    dist (g • L.pushforwardDefRFiltration c ξ) (L.pushforwardDefRFiltration c field47) ≤ δ := by
  obtain ⟨π, R, hν, pos, hR, hπ, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, push⟩ := FintypeZeroIsValidImp.app_eq7 L g
  obtain ⟨ζ, hζ, -⟩ := L.aux291 hν pos hR hπ (fun i => g • z i) fun i => (stepSub_imp_stepSub_smul (δ := 0) g).1 (hz i)
  rw [← ev, ← push ν ϑ z ξ ζ h6 h hζ]
  exact (L.dist_pushforwardDef_le_dist c ζ field47).trans ((hζ.subLe h').trans (Finset.expect_le Finset.univ_nonempty fun i _ => hd i))
theorem dependsOnRV_pushforwardDef (L : ValLatticeTotalOfEq W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (h6 : 0 ≤ ϑ)
    {Z : Omega → Γ} {z : ι → W.M.F} (hz : ∀ i, DependsOnRV Z (z i)) {ξ : RFiltration L.S} (h : L.NeAndNe ν ϑ z ξ) (c : K) :
    DependsOnRV Z (L.pushforwardDefRFiltration c ξ) := fun g hg => by
  obtain ⟨Ψ, ev, -, -, push⟩ := FintypeZeroIsValidImp.app_eq7 L g
  rw [← ev, ← push ν ϑ z ξ ξ h6 h (by simpa only [hz _ g hg] using h)]

private theorem le_lam_and_zero (c : ℕ) : ∀ᶠ s : Sc in abs5, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.lamInvPow (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.lamInvPow (c + 1) ^ 2 := by
  filter_upwards [le_lam 20, le269 1, mul_lam_pow_le 64 (14 * c + 6)] with s hl hJ₁ tendstoAtTop
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.lamInvPow, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.lamInvPow (c + 1) ^ 2 := by rw [Sc.lamInvPow, inv_pow]; field_simp; ring

theorem split (c : ℕ) : ∀ᶠ s : Sc in abs5, ∀ {K : Type} [Field K] [Infinite K] (W : FieldSystem K) [W.IsDense]
    (L : ValLatticeTotalOfEq W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : Omega → Γ) (Z : Omega → Δ) (x field112 z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ r3 ξ : RFiltration L.S),
    Pred16 ν s.J⁻¹ → s.lamInvPow c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → IsUniform E → Indep E Z →
    (∀ i, InPolar (x i) ∧ DependsOnRV E (x i) ∧ StepSubEq (field112 i) R ∧ dist (field112 i) (x i) ≤ s.lamInvPow (c + 1)) → InPolar x₀ → DependsOnRV E x₀ →
    (∀ i, DependsOnRV Z (z i) ∧ StepSubEq (z i) R ∧ nrm (z i) ≤ m) →
    StepSubEq χ R → L.integralStepTheorem χ ≠ ∞ → ϑ * (L.integralStepTheorem χ).toReal ≤ 1 →
    (∀ i, dist (L.pushforwardDefRFiltration (ν i) χ) (x i) ≤ 3) → dist (L.pushforwardDefRFiltration c₀ χ) x₀ ≤ 3 →
    L.NeAndNe ν ϑ z r3 → StepSubEq r3 R → L.NeAndNe ν ϑ (fun i => field112 i ⊞₂ z i) ξ → StepSubEq ξ (2 * R) →
    dist (L.pushforwardDefRFiltration c₀ ξ) (x₀ ⊞₂ L.pushforwardDefRFiltration c₀ r3) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [le_lam_and_zero c] with s ⟨hl, tendstoAtTop, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x field112 z x₀ c₀ χ r3 ξ
    hν h6 hR _ hE hi hx n₀ f₀ hz hχ fin x2 imp2 dist_le_mul5 h₀ r₀ h r
  have pos : 0 < s.lam := by linarith
  have h8 : 0 ≤ ϑ := le_trans (by unfold Sc.lamInvPow; positivity) h6
  have h9 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h6 (by positivity))
    rw [Sc.lamInvPow, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.lamInvPow (c + 1) ≤ 1 / 20 := by
    rw [Sc.lamInvPow, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact FintypeZeroIsValidImp.dist_pushforwardDef_pow_le hν (by positivity) (one_le_pow₀ (by linarith)) h9 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin x2
    imp2 dist_le_mul5 h₀ r₀ (dependsOnRV_pushforwardDef L h8 (fun i => (hz i).1) h₀) h r

end CoreLib.ModP
