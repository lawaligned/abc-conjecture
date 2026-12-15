module

public import Arithmetic.CoreLib.Networks.RelSupEqGtZeroAddZero
public import Arithmetic.CoreLib.Sample
import Arithmetic.CoreLib.Networks.NonemptyZeroImp3
import Arithmetic.CoreLib.Networks.HeightFnLawOnEqGaussianReal

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def integralExpMax (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def gaussianRealZeroOne2 (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace FintypeImpTagImpTag
variable {r : FintypeImpTagNamespace E E} (h : FintypeImpTagImpTag r) (ρ : ZeroImpSubUnitImp r)
include h

theorem rel_zero_eq_ofReal_gaussianReal_norm (e : E) (b : ℝ) :
    ρ.M.rel (ρ.eq7 e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (gaussianRealZeroOne2 ‖e‖ b) := by
  obtain ⟨W⟩ := NSAntiAntitoneEq.nonempty_zero h ρ
  rw [← NSAntiAntitoneEq.ofReal_theorem_eq_rel h, ← NSAntiAntitoneEq.heightFn_real_ici_eq h W, NSAntiAntitoneEq.heightFn_lawOn_eq_gaussianReal,
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem rel_zero_eq_ofReal2 (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.eq7 ξ a ⟨0, 0⟩ ⊓ ρ.eq7 η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (gaussianRealZeroOne p q s a b) := by
  obtain ⟨W⟩ := NSAntiAntitoneEq.nonempty_zero h ρ
  have corner := RFiltration.joint_real_ici_eq_step (NSAntiAntitoneEq.heightFn h W ξ) (NSAntiAntitoneEq.heightFn h W η) a b
  rw [NSAntiAntitoneEq.joint_heightFn_eq_gaussianReal h W ξ η hp hq hs, NSAntiAntitoneEq.heightFn_step_heightFn_step, NSAntiAntitoneEq.read_unit_eq_rel W
      (le_inf (NSAntiAntitoneEq.zero_le21 ρ _ _ _) (NSAntiAntitoneEq.zero_le21 ρ _ _ _)) (inf_le_left.trans (NSAntiAntitoneEq.zero_le_zero6 ρ _ _ _)),
    gaussianRealZeroOneProdGaussianReal, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)] at corner
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (NSAntiAntitoneEq.rel_ne8 h ρ ξ a 0)
    (ρ.M.rel_le_rel7 inf_le_left _)), ← corner]
  rfl

theorem unit_eq_gt_zero_bool_eq_gt (ξ : E) (β β' : ℝ) :
    r.fn47 (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = integralExpMax ‖ξ‖ β β' := by
  obtain ⟨ρ⟩ := r.nonempty_zeroImp5
  obtain ⟨W⟩ := NSAntiAntitoneEq.nonempty_zero h ρ
  have len := ρ.rel_low_eq (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) fun _ : Unit => ⟨0, 0⟩
  have high : ρ.high (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩ := by
    simp [ZeroImpSubUnitImp.high]
  have low : ρ.low (fun _ : Unit => ⟨0, 0⟩) = ρ.K ⟨0, 0⟩ := by simp [ZeroImpSubUnitImp.low]
  rw [high, low, NSAntiAntitoneEq.rel_zero_eq_integral_ofReal_exp_max h W, NSAntiAntitoneEq.heightFn_lawOn_eq_gaussianReal, lintegral_map (by fun_prop) (by fun_prop)] at len
  rw [integralExpMax, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop), len]
  exact (ENNReal.toReal_ofReal (NNReal.coe_nonneg _)).symm

theorem bool_eq_gt_sub_unit_eq_gt (ζ : E) (β β' : ℝ) :
    r.fn47 (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) = integralExpMax ‖ζ‖ β β' := by
  rw [← h.aux27.unit_eq_gt_zero_bool_eq_gt]
  refine congrArg NNReal.toReal (Eq.trans ?_ (r.eq_sub_comp_sub_comp_transpose _ _ _).symm)
  congr 1
  · funext o
    cases o <;> rfl
  · funext _
    simp [Tag.sub6]

end FintypeImpTagImpTag
end CoreLib.Networks
