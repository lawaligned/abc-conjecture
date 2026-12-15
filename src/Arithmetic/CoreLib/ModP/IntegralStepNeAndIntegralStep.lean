module

public import Arithmetic.CoreLib.ModP.SqrtPowTheorem
public import Arithmetic.CoreLib.ModP.DistPushforwardDefLeDist
public import Arithmetic.CoreLib.ModP.AlmostAllLamInvPrimeWindowEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.FintypeZeroIsValidImp
open MetricCone

theorem nrm_le_nrm_add_nrm {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] (x y : X) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by
  simpa [nrm] using dist_dist2 x y 0 0

theorem nrm_le_dist_add {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : nrm x ≤ dist x y + nrm y := dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {hM : M.totalOf = 1} {L : ValLatticeTotalOfEq M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F} {ξ ζ : RFiltration L.S}

abbrev field32 (L : ValLatticeTotalOfEq M hM) (ν : ι → K) (z : ι → M.F) (ξ : RFiltration L.S) : ℝ :=
  sqrtPowTheorem fun i => dist (z i) (L.pushforwardDefRFiltration (ν i) ξ)

omit [Nonempty ι] in
theorem distPow_eq_pow_div (z : ι → M.F) (ξ : RFiltration L.S) : L.distPowDiv ν ϑ z ξ = field32 L ν z ξ ^ 2 / 2 + ϑ * (L.integralStepTheorem ξ).toReal := by
  rw [sqrtPow_pow_eq_pow, ValLatticeTotalOfEq.distPowDiv]

theorem field_le_and_mul (h : L.NeAndNe ν ϑ z ξ) (h6 : 0 ≤ ϑ) (hz : ∀ i, nrm (z i) ≤ m) :
    field32 L ν z ξ ≤ m ∧ ϑ * (L.integralStepTheorem ξ).toReal ≤ m ^ 2 / 2 := by
  have hm : 0 ≤ m := (zero_le_nrm _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, nrm (z i) ^ 2) ≤ m ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun i _ => pow_le_pow_left₀ (zero_le_nrm _) (hz i) 2
  have en := h.distPow_le_nrm_pow
  rw [distPow_eq_pow_div] at en
  have dg : 0 ≤ ϑ * (L.integralStepTheorem ξ).toReal := by positivity
  exact ⟨(abs_le_of_sq_le_sq' (by linarith) hm).2, by linarith [sq_nonneg (field32 L ν z ξ)]⟩

theorem nrm_le (h : L.NeAndNe ν ϑ z ξ) (h6 : 0 ≤ ϑ) (hz : ∀ i, nrm (z i) ≤ m) : nrm ξ ≤ m := by
  have hm : 0 ≤ m := (zero_le_nrm _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, inner_ (z i) (L.pushforwardDefRFiltration (ν i) ξ)) ≤ m * nrm ξ :=
    Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans <| (abs_inner__abs_le_nrm_mul_nrm _ _).trans <| by
      rw [L.nrm_pushforwardDef_eq_nrm]
      exact mul_le_mul_of_nonneg_right (hz i) (zero_le_nrm _)
  have self := h.innerSub_eq_nrm_pow
  have dg : 0 ≤ ϑ * (L.integralStepTheorem ξ).toReal := by positivity
  rw [ValLatticeTotalOfEq.inner_SubMul] at self
  nlinarith [zero_le_nrm ξ]

theorem sqrtPow_eq_gt_dist_pushforwardDef_le (hν : Pred16 ν π) (hR : 0 ≤ R) (hξ : StepSubEq ξ R) (hζ : StepSubEq ζ R) (h₁ : L.integralStepTheorem ξ ≠ ∞)
    (h₂ : L.integralStepTheorem ζ ≠ ∞) (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.integralStepTheorem ξ).toReal + (L.integralStepTheorem ζ).toReal))) ≤ ε ^ 2) :
    sqrtPowTheorem (fun i => dist (L.pushforwardDefRFiltration (ν i) (ξ ⊞₂ ζ)) (L.pushforwardDefRFiltration (ν i) ξ ⊞₂ L.pushforwardDefRFiltration (ν i) ζ)) ≤ ε := by
  refine sqrtPow_le hε₀ ((Finset.expect_le_expect fun i _ => L.dist_pushforwardDef_pow_le_mul_inner_ (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.inner__pushforwardDef_sub_inner_ hν hR hξ hζ h₁ h₂]

theorem integralStep_ne_and_integralStep (hξ : StepSubEq ξ R) (hζ : StepSubEq ζ R) (h₁ : L.integralStepTheorem ξ ≠ ∞) (h₂ : L.integralStepTheorem ζ ≠ ∞) :
    L.integralStepTheorem (ξ ⊞₂ ζ) ≠ ∞ ∧ (L.integralStepTheorem (ξ ⊞₂ ζ)).toReal ≤ (L.integralStepTheorem ξ).toReal + (L.integralStepTheorem ζ).toReal := by
  have fin := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  refine ⟨ne_top_of_le_ne_top fin (L.integralStep_le_integralStep_add_integralStep hξ hζ), ?_⟩
  rw [← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono fin (L.integralStep_le_integralStep_add_integralStep hξ hζ)

theorem fn216 {x : ι → M.F} {χ h8 : RFiltration L.S} {β : ℝ} (hν : Pred16 ν π) (h6 : 0 ≤ ϑ) (hR : 0 ≤ R) (hβ : 0 ≤ β)
    (hz : ∀ i, nrm (z i) ≤ m) (hχ : StepSubEq χ R) (fin : L.integralStepTheorem χ ≠ ∞) (hx : ∀ i, dist (x i) (L.pushforwardDefRFiltration (ν i) χ) ≤ β)
    (h₀ : L.NeAndNe ν ϑ z h8) (h9 : StepSubEq h8 R) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.integralStepTheorem χ).toReal + (L.integralStepTheorem h8).toReal))) ≤ ε ^ 2) :
    L.distPowDiv ν ϑ (fun i => x i ⊞₂ z i) (χ ⊞₂ h8) ≤
      L.distPowDiv ν ϑ z h8 + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.integralStepTheorem χ).toReal := by
  have fn103 : field32 L ν (fun i => x i ⊞₂ z i) (χ ⊞₂ h8) ≤ field32 L ν z h8 + (β + ε) := by
    refine (sqrtPow_le_sqrtPow_add hβ (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right (sqrtPow_eq_gt_dist_pushforwardDef_le hν hR hχ h9 fin h₀.1 hε₀ hε) _) _)
    linarith [dist_triangle_right (x i ⊞₂ z i) (L.pushforwardDefRFiltration (ν i) (χ ⊞₂ h8)) (L.pushforwardDefRFiltration (ν i) χ ⊞₂ L.pushforwardDefRFiltration (ν i) h8),
      dist_dist2 (x i) (z i) (L.pushforwardDefRFiltration (ν i) χ) (L.pushforwardDefRFiltration (ν i) h8), hx i]
  have sq := pow_le_pow_left₀ (zero_le_sqrtPow _) fn103 2
  have cross := mul_le_mul_of_nonneg_right (field_le_and_mul h₀ h6 hz).1 (add_nonneg hβ hε₀)
  have dg := mul_le_mul_of_nonneg_left (integralStep_ne_and_integralStep hχ h9 fin h₀.1).2 h6
  rw [distPow_eq_pow_div, distPow_eq_pow_div]
  linarith

theorem dist_pushforwardDef_pow_le_mul_add_pow {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ h8 : RFiltration L.S} {β : ℝ} (hν : Pred16 ν π) (hR : 0 ≤ R)
    (hχ : StepSubEq χ R) (fin : L.integralStepTheorem χ ≠ ∞) (h9 : StepSubEq h8 R) (h10 : L.integralStepTheorem h8 ≠ ∞) (hm : nrm h8 ≤ m)
    (hx : ∀ i, dist (L.pushforwardDefRFiltration (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.pushforwardDefRFiltration c₀ χ) x₀ ≤ β)
    (neImpImp : ∀ i, inner_ (L.pushforwardDefRFiltration (ν i) h8) (x i) = 0) (h11 : inner_ (L.pushforwardDefRFiltration c₀ h8) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.integralStepTheorem χ).toReal + (L.integralStepTheorem h8).toReal))) ≤ ε ^ 2) :
    dist (L.pushforwardDefRFiltration c₀ (χ ⊞₂ h8)) (L.pushforwardDefRFiltration c₀ χ ⊞₂ L.pushforwardDefRFiltration c₀ h8) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have small : ∀ (c : K) (y : M.F), dist (L.pushforwardDefRFiltration c χ) y ≤ β → inner_ (L.pushforwardDefRFiltration c h8) y = 0 →
      |inner_ (L.pushforwardDefRFiltration c χ) (L.pushforwardDefRFiltration c h8)| ≤ m * β := fun c y hy h0 => by
    have := abs_inner__sub_inner_ (L.pushforwardDefRFiltration c h8) (L.pushforwardDefRFiltration c χ) y
    rw [h0, sub_zero, inner__eq_inner_, L.nrm_pushforwardDef_eq_nrm] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((zero_le_nrm _).trans hm))
  have drop := L.inner__pushforwardDef_sub_inner_ hν hR hχ h9 fin h10
  have low : -(m * β) - inner_ χ h8 ≤ 𝔼 i, (inner_ (L.pushforwardDefRFiltration (ν i) χ) (L.pushforwardDefRFiltration (ν i) h8) - inner_ χ h8) :=
    Finset.le_expect Finset.univ_nonempty fun i _ => by linarith [(abs_le.1 (small _ _ (hx i) (neImpImp i))).1]
  linarith [L.dist_pushforwardDef_pow_le_mul_inner_ c₀ χ h8, (abs_le.1 (small _ _ hx₀ h11)).2]

end CoreLib.ModP.FintypeZeroIsValidImp
