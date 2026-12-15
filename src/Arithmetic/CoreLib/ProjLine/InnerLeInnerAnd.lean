module

public import Arithmetic.CoreLib.ProjLine.NrmEqNrm
import Arithmetic.CoreLib.ProjLine.Lemmas2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace DefEqEq
variable (ξ η : DefEqEq Λ M) (s : OnePoint K) (z z' : M.F)
theorem eqEq_eq_inner_ : eqEq3 s z (fn274 Λ z') = inner_ z z' := by
  rw [eqEq3, fn274, RFiltration.integralIoi_pushforward_eq_integralIoi, inner__eq_inner_, RFiltration.inner__eq_integralIoi_eq_gt_inner__indic]
  exact congrArg (RFiltration.integralIoiZeroStepAdd · z') (funext fun S => Pred36.eqEq_eq_inner_ s z S)
theorem eqEq_zero_eq_zero4 : eqEq3 s (0 : M.F) ξ = 0 := NSAux20.eqEq_zero_eq_zero4 ξ s
theorem eqEq_zero_defEq_eq : eqEq3 s z (0 : DefEqEq Λ M) = 0 := RFiltration.integralIoi_zero_rFiltration_eq (NSAux20.eqEq_bot_pred_eq_zero s z)
theorem eqEq_smul_eq_mul_eqEq (a : ℝ≥0) : eqEq3 s z (a • ξ) = a * eqEq3 s z ξ := NSAux20.eqEq_smul_eq_mul_eqEq s z a ξ
theorem integralStep_smul_eq_mul_integralStep (a : ℝ≥0) : integralStepDef (a • ξ) = a * ξ.integralStepDef :=
  RFiltration.integral_smul_step_eq (Pred36.bot_sub_unit_eq (Λ := Λ) (M := M) ▸ Pred36.eqZero2 ⊥) (Pred36.top_sub_unit_eq (Λ := Λ) (M := M) ▸ Pred36.eqZero2 ⊤) a ξ
theorem eqEq_sub_eqEq_le_nrm_mul_dist : eqEq3 s z ξ - eqEq3 s z η ≤ nrm z * dist ξ η := NSAux20.eqEq_sub_eqEq_le_nrm_mul_dist ξ η s z
theorem eqEq_add_le_eqEq : eqEq3 s z ξ + inner_ (fn274 Λ z') ξ ≤ eqEq3 s (z ⊞₂ z') ξ :=
  NSAux20.le74 (F := fun ξ => eqEq3 s z ξ + inner_ (fn274 Λ z') ξ) (by unfold inner_ nrm; fun_prop) (by fun_prop)
    (fun f c => NSAux20.eqEq_projLine_add_inner_ c f s z z') ξ
theorem eqEq_le_inner_ : eqEq3 s z ξ ≤ inner_ z (ξ.eq20 s) :=
  NSAux20.le74 (by fun_prop) (continuous_eq_gt_inner__one.comp (continuous_const.prodMk (NSAux20.continuous_eq_gt3 s)))
    (fun f c => NSAux20.eqEq_projLine_le_inner_ c f s z) ξ
theorem eqEq_sub_eqEq_sub_eqEq_sub_eqEq : (eqEq3 s z ξ - eqEq3 s z' ξ) - (eqEq3 s z η - eqEq3 s z' η) ≤ dist z z' * dist ξ η :=
  NSAux20.le146 (F := fun ξ η => (eqEq3 s z ξ - eqEq3 s z' ξ) - (eqEq3 s z η - eqEq3 s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop) (fun f c c' => NSAux20.eqEq_projLine_sub_eqEq_projLine_sub_eqEq c c' f s z z') ξ η
theorem eqEq_sub_eqEq_le_dist_mul : eqEq3 s z ξ - eqEq3 s z' ξ ≤ dist z z' * nrm ξ := by
  simpa only [eqEq_zero_defEq_eq, sub_zero, nrm] using eqEq_sub_eqEq_sub_eqEq_sub_eqEq ξ 0 s z z'
theorem memIcc_eqEq : MemIccZeroOneSub fun z => eqEq3 s z ξ := fun z z' t ht =>
  NSAux20.le74 (F := fun ξ => (1 - t) * eqEq3 s z ξ + t * eqEq3 s z' ξ) (by fun_prop) (by fun_prop)
    (fun f c => NSAux20.memIcc_eq_gt_eqEq c f s z z' t ht) ξ
theorem inner__sub_sqrt_dist : inner_ ξ η - √(dist z z' ^ 2 + nrm ξ ^ 2 - 2 * (eqEq3 s z' ξ - eqEq3 s z ξ)) * nrm η ≤
    eqEq3 s z' η - eqEq3 s z η :=
  NSAux20.le146
    (F := fun ξ η => inner_ ξ η - √(dist z z' ^ 2 + nrm ξ ^ 2 - 2 * (eqEq3 s z' ξ - eqEq3 s z ξ)) * nrm η)
    (G := fun _ η => eqEq3 s z' η - eqEq3 s z η) (by unfold inner_ nrm; fun_prop) (by fun_prop)
    (fun f c c' => NSAux20.inner__projLine_sub_sqrt c c' f s z z') ξ η
theorem dist4 (h : dist z z' * nrm ξ ≤ eqEq3 s z' ξ - eqEq3 s z ξ) :
    dist z z' * inner_ ξ η ≤ nrm ξ * (eqEq3 s z' η - eqEq3 s z η) := by
  rcases (zero_le_nrm ξ).eq_or_lt with h₀ | pos
  · rw [← h₀, nrm_eq_zero_iff.1 h₀.symm, inner__zero_eq_zero4, mul_zero, zero_mul]
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, dist z z' = a * nrm ξ :=
    ⟨⟨dist z z' / nrm ξ, div_nonneg dist_nonneg pos.le⟩, (div_mul_cancel₀ _ pos.ne').symm⟩
  have err := inner__sub_sqrt_dist (a • ξ) η s z z'
  rw [eqEq_smul_eq_mul_eqEq, eqEq_smul_eq_mul_eqEq, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_, ← ha, Real.sqrt_eq_zero_of_nonpos, zero_mul, sub_zero] at err
  · rw [ha, mul_comm (a : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left err pos.le
  · have := mul_le_mul_of_nonneg_left h a.coe_nonneg
    rw [mul_left_comm, ← ha] at this
    linarith
section
variable {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
  (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A)
theorem eq443 : (ξ.hom φ hφ).eq20 s = FinSystem.fn101 φ hφ (ξ.eq20 s) := rfl
theorem eqEq_eq_eqEq7 : eqEq3 s (FinSystem.fn101 φ hφ z) (ξ.hom φ hφ) = eqEq3 s z ξ := by
  rw [eqEq3, hom, RFiltration.integralIoi_pushforward_eq_integralIoi, funext (Pred36.eqEq_eq_eqEq7 φ hφ s z), eqEq3]
end
theorem eq461 [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.fn217 γ).eq20 s = ξ.eq20 (γ • s) := rfl
theorem inner__eq_inner__and_integralStep_eq [DecidableEq K] (γ : GL (Fin 2) K) : inner_ (ξ.fn217 γ) (η.fn217 γ) = inner_ ξ η ∧ (ξ.fn217 γ).integralStepDef = ξ.integralStepDef ∧
    eqEq3 s z (ξ.fn217 γ) = eqEq3 (γ • s) z ξ :=
  ⟨RFiltration.inner__pushforward_eq_inner_2 _ _ _ (Pred36.fn217 γ).map_inf ξ η, lintegral_congr fun a => Pred36.eq516 γ (ξ.step a),
    (RFiltration.integralIoi_pushforward_eq_integralIoi ..).trans (congrArg (RFiltration.integralIoiZeroStepAdd · ξ) (funext (Pred36.eqEq_eq_eqEq5 γ s z)))⟩
theorem eq_one15 : ξ.frobIter.eq20 s = ξ.eq20 (Λ.up 1 s) := rfl
theorem inner__frobIter_eq_inner_ : inner_ ξ.frobIter η.frobIter = inner_ ξ η ∧ ξ.frobIter.integralStepDef = Λ.q * ξ.integralStepDef ∧
    eqEq3 s ((Λ.q : ℝ≥0) • z) ξ.frobIter = Λ.q * eqEq3 (Λ.up 1 s) z ξ :=
  ⟨RFiltration.inner__pushforward_eq_inner_2 _ _ _ (Pred36.frobIter (Λ := Λ) (M := M)).map_inf ξ η,
    (lintegral_congr fun a => Pred36.frobIter_eq_mul (ξ.step a)).trans (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)),
    (RFiltration.integralIoi_pushforward_eq_integralIoi ..).trans ((congrArg (RFiltration.integralIoiZeroStepAdd · ξ) (funext (Pred36.eqEq_ge_zero_smul s z))).trans
      (RFiltration.integralIoi_eq_gt_mul ..))⟩
theorem inner__le_inner__and {N : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M N) :
    inner_ ξ η ≤ inner_ (ξ.eq54 d) (η.eq54 d) ∧ nrm (ξ.eq54 d) = nrm ξ := RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ ξ η
end DefEqEq
end ProjLine
end CoreLib
