module

public import Arithmetic.CoreLib.ModP.ExistsFinSystemLift
import Arithmetic.CoreLib.JetTheory.InPolarAux
import Arithmetic.CoreLib.JetTheory.Lemmas7
import Arithmetic.CoreLib.JetTheory.ZeroEqGtZeroFinsetEqOfExistsLift
import Arithmetic.CoreLib.ModP.InPolarEqGtZeroFinsetEq
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp
import Arithmetic.CoreLib.ModP.AdmissibleWtMemIco
import all Arithmetic.CoreLib.ModP.OmegaImpZMod

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib.JetTheory.NSAux3
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {η l η' l' : ℝ} {j : ℕ} [W.IsDense]
  {G G' : OmegaImpZMod W j} {O : FinSystemVecNe D η l G} {O' : FinSystemVecNe D η' l' G'}

private theorem lift_indicator_eq_gt (O : FinSystemVecNe D η l G) (h : ModP.Struct39 p η l) (hG : And3 D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • ofRVPDigitZero G E := by
  convert (O.lift_one_ofRVP h hG).smul h hG c using 1
  · simp
  · funext μ
    simp

private theorem le201 (h' : ModP.Struct39 p η' l') (sub : window η' l' ⊆ window η l) {μ : ℝ} (hμ : 1 ≤ μ) :
    fn235 η' l' μ ≤ (upperEndToNNRealDef η' l' • windowInd η l) μ := by
  by_cases mem : μ ∈ window η l
  · have low : fn235 η' l' μ ≤ upperEndToNNRealDef η' l' := Real.toNNReal_mono ((min_le_left _ _).trans (by linarith))
    simpa [windowInd, mem] using low
  · exact (not_lt.1 fun pos => mem (sub ((h'.le201 μ).2.1 pos))).trans zero_le

omit [Fact p.Prime] in
private theorem toNNReal_le_upperEnd (h : ModP.Struct39 p η l) : l.toNNReal ≤ upperEndToNNRealDef η l :=
  Real.toNNReal_le_toNNReal (by rw [upperEnd]; nlinarith [h.zeroLt6, h.field51])

variable (h : ModP.Struct39 p η l) (h' : ModP.Struct39 p η' l') (hG : And3 D η l j G) (hG' : And3 D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem aux345 (O : FinSystemVecNe D η l G) {q' : OmegaImpZMod W (j + 1)} (hq' : O'.Lift (upperEndToNNRealDef η' l') (fn235 η' l') q') :
    ∃ q, O.Lift (upperEndToNNRealDef η' l') (fn235 η' l') q ∧ Le q' q := by
  have hf := lift_indicator_eq_gt O h hG l'.toNNReal
  have hf' := lift_indicator_eq_gt O' h' hG' l'.toNNReal
  have hy := fun c => (O.lift_zero_eq_gt_smul_add_one h hG c).eqvIsEqvIsEqvIs
  have hy' := fun c => (O'.lift_zero_eq_gt_smul_add_one h' hG' c).eqvIsEqvIsEqvIs
  obtain ⟨q, hq, absEqZeroAdd⟩ := zero_eqGt_zeroFinset_eq_of_exists_lift O h hG h' MeasurableSet.univ (Set.subset_univ _) hf
  have ltOfRV : Le (ofRVPDigitZero G') (ofRVPDigitZero G) := ofRVP hG'.eqvIsEqvIsEqvIs.eqv (hG'.ofRV4 h') hG.eqvIsEqvIsEqvIs.eqv le
  have field126 : Le (G'.up (j + 1)) (G.up (j + 1)) := NSAux15.le_pow5 j.le_succ le
  have eqv := eqv_aux hf.eqvIsEqvIsEqvIs.eqv (hy l'.toNNReal).eqv
  refine ⟨q, hq, aux222 (s := (6 : ZMod p)) hq'.eqvIsEqvIsEqvIs (hy' (upperEndToNNRealDef η' l')) hq.eqvIsEqvIsEqvIs.eqv (hy (upperEndToNNRealDef η' l')) ?_⟩
  exact le_zero12 (θ := fn109 η' l') (C := zeroFinsetZMod p) (s := (6 : ZMod p)) (eqv_aux hf'.eqvIsEqvIsEqvIs.eqv (hy' l'.toNNReal).eqv) eqv
    (fun E E' hE => hf'.eqGt_eq_gt_eq_gt_smul_add h' hG' hE.aux165 _ hE.aux451 _ (fun v _ => (eqv v).dependsOnRV hE.snd) _)
    (fun E => inPolar_aux hq'.eqvIsEqvIsEqvIs (hy' _) _) (fun E => inPolar_aux hq.eqvIsEqvIsEqvIs (hy _) _)
    (fun E hE => NSAux15.inPolar_eqGt_zeroFinset_eq h' hG' hq' MeasurableSet.univ (Set.subset_univ _) hf' hE) (fun E hE => absEqZeroAdd _ _ hE)
    (aux428 hf'.eqvIsEqvIsEqvIs (hy' _) hf.eqvIsEqvIsEqvIs.eqv (hy _).eqv (ltOfRV.smul _) (field126.smul _))

theorem aux327 (sub : window η' l' ⊆ window η l) {G₁ o1 q q' : OmegaImpZMod W (j + 1)} (hG₁ : And3 D η l (j + 1) G₁)
    (step : ExistsFinSystemLift D η l G G₁ q) (step_sub_eq_abs : ExistsFinSystemLift D η' l' G' o1 q') : Le o1 G₁ := by
  obtain ⟨O, lift, -⟩ := step
  obtain ⟨O', -, hq', imp2⟩ := step_sub_eq_abs
  obtain ⟨q'', hq'', le₁⟩ := aux345 h h' hG hG' le O hq'
  have le24 := lift.smul h hG (upperEndToNNRealDef η' l')
  have le₂ : Le q' fun E => upperEndToNNRealDef η' l' • G₁ E := le₁.trans hq'.eqvIsEqvIsEqvIs.eqv hq''.eqvIsEqvIsEqvIs le24.eqvIsEqvIsEqvIs.eqv
    (hq''.mono h hG le24 (mul_one _).ge fun μ hμ => le201 h' sub hμ.1)
  have h6 : ∀ ρ : ℝ≥0, 1 ≤ ρ → Le (aux28 W l'.toNNReal fun E => ρ • q' E) fun E => l'.toNNReal • G₁ E :=
    fun ρ hρ => by
      have top : ∀ E, IsUniform E → aux28 W l'.toNNReal (fun E => (ρ * upperEndToNNRealDef η' l') • G₁ E) E = l'.toNNReal • G₁ E :=
        fun E hE => hG₁.aux_eq_gt_smul h ((toNNReal_le_upperEnd h').trans (le_mul_of_one_le_left' hρ)) hE
      have eqvIsEqvIsEqvIs := eqvIs_eq_gt_smul2 hG₁.eqvIsEqvIsEqvIs (ρ * upperEndToNNRealDef η' l')
      refine aux107 (aux411 (eqvIs_eq_gt_smul2 hq'.eqvIsEqvIsEqvIs ρ) eqvIsEqvIsEqvIs _ (O'.lift_toNNReal_eq_gt h' hG' hq' hρ).eqvIsEqvIsEqvIs
        ⟨eqv_aux3 eqvIsEqvIsEqvIs.eqv _, fun E hE => top E hE ▸ (hG₁.eqvIsEqvIsEqvIs.inPolar E hE).smul _⟩ ?_) top
      simpa only [mul_smul] using le₂.smul ρ
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  refine aux181 (Real.toNNReal_pos.2 (by linarith [h'.field51] : 0 < l')).ne'
    (aux142 (fun n => h6 _ (one_le n)) fun E hE => ?_)
  have lim : Tendsto (fun n : ℕ => l' ^ 2 / ((n + 1 : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l' ^ 2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => Real.le_sqrt_of_sq_le (imp2 _ (one_le n) E hE)) ?_)
  simpa using lim.sqrt

end CoreLib.JetTheory.NSAux3
