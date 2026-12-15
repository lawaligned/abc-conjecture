module
public import Arithmetic.CoreLib.ModP.LiftOneSmulWindowIndAndEq
import all Arithmetic.CoreLib.ModP.LiftOneSmulWindowIndAndEq
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp
import Arithmetic.CoreLib.ModP.InPolarEqGtZeroFinsetEq

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.EqEq
open MetricCone Convexity ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p}

open NSAux15 in
theorem aux440 [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : ModP.Struct39 p η l) (T : Zero4 D η l) (n : ℕ) :
    ∃ T' : Zero3 D n η l, ∀ j, T'.G j = (T.G j).up n := by
  choose O hG' hq imp2 using T.step
  have hG := T.good
  have hf := fun j => (O j).lift_one_ofRVP h (hG j)
  exact ⟨{
    G j := (T.G j).up n
    f j := (ofRVPDigitZero (T.G j)).up n
    q j := (T.q j).up n
    zeroEqZero E := by rw [T.zero]
    eqvIs3 j hj := eqvIs6 hj (hG j).eqvIsEqvIsEqvIs
    le26 j hj E E' := eq376 hj _
    field121 j hj β E := eq_gt_mul_eq hj (hG j).unit β
    field126 j j' := T.le_pow5 h
    ofRV3 j hj := ofRV5 hj (hG j).eqvIsEqvIsEqvIs.eqv ((hG j).ofRV4 h)
    inner_OfRV j hj E hE := ⟨((hG j).bigSum_eq_gt_lt h hj).2.2.2.2.1 E hE, (hG j).nrm_pow_eq h (isUniform_truncMod_comp hj hE)⟩
    field132 j hj := ((hG j).bigSum_eq_gt_lt h hj).2.2.2.2.2
    ltIsUniformPairedImp j hj L L' hL := by simpa only [one_smul] using eq_gt_add_mul_smul_eq_smul h (hG j) hj (hG' j) hL
    eqvIs j hj := eqvIs6 hj (hf j).eqvIsEqvIsEqvIs
    ofRV2 j hj := ofRV5 hj (hf j).eqvIsEqvIsEqvIs.eqv ((hG j).ofRV2 h)
    ltIsUniformImpNrmPow j hj E hE := ((hG j).inner__ofRV_ofRVP_eq h (isUniform_truncMod_comp hj hE)).2
    ltZModPow j hj E E' := eq376 hj _
    field96 j hj := NSAux15.le_pow5 hj ((hG j).field96 h)
    eq77 j hj L L' hL := by simpa only [one_smul] using eq_gt_add_mul_smul_eq_smul h (hG j) hj (hf j) hL
    ltAddOne j hj := NSAux15.le_pow5 hj ((hG' j).mono h (hG j) (hf j) le_rfl fun μ _ =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
    ltEqvIs j hj := eqvIs6 hj (hq j).eqvIsEqvIsEqvIs
    ltZModPowAddOne j hj E E' := eq376 hj _
    ltZModPowIsUniformImp j hj β E := eq_gt_mul_eq hj (fun β _ => (hq j).twistBy h (hG j) β) β
    lt2 j hj := NSAux15.le_pow5 hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl)
    field141 j hj := eq_gt_smul_ofRV2 hj (hq j).eqvIsEqvIsEqvIs.eqv (hq j).le
    ltIsUniformImpNrmLe j hj E hE := nrm_le_mul_mul h (hG j) (hq j) hj.le (isUniform_truncMod_comp hj hE)
    ltIsUniformPaired2 j hj L L' := eq_gt_add_mul_smul_eq_smul h (hG j) hj (hq j)
    field142 j hj α := field142 h (hG j) hj (hG' j)
    field134 j hj α hα α' hα' E := field134 h (hG j) hj (hG' j) hα hα'
    field148 j hj α hα L L' := field148 h (hG j) hj (hG' j) hα
    pred_pred_pred_pred j hj α hα E E' := pred_pred_pred_pred h (hG j) hj (hG' j) (hq j) hα
    field149 j hj x hx E₁ E₂ := field149 h (hG j) hj (hG' j) (hq j) hx
    field166 j hj ρ hρ := field166 h (hG j) hj (hq j) hρ (imp2 j ρ hρ)
    ltGeZeroLeImp j hj c ϱ x2 E E' := condProj_smul_ofRV_eq h (hG j) hj x2
    geZero2 j hj α hα C E₁ E₂ s := geZero2 h (hG j) hj (hG' j) hα C s
    field140 j hj C E₁ E₂ s := field140 h (hG j) hj (hq j) C s }, fun _ => rfl⟩

end CoreLib.JetTheory.EqEq
