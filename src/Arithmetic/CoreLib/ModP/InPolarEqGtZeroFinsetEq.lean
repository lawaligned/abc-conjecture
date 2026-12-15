module

public import Arithmetic.CoreLib.ModP.ExistsFinSystemLift
import Arithmetic.CoreLib.ModP.AdmissibleWtMemIco

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAux15
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j} [W.IsDense]

private theorem windowInd_mul_windowInd_eq_windowInd (μ : ℝ) : (windowInd η l μ * windowInd η l μ : ℝ) = windowInd η l μ := by
  by_cases hμ : μ ∈ window η l <;> simp [windowInd, hμ]
private theorem integral_mul_restrictIco_le (D : ImpGeZeroImpOmega W) (h : Struct39 p η l) :
    ∫ μ, (fn235 η l μ * fn235 η l μ : ℝ) ∂restrictIcoOne p ≤ (η * l / 2) ^ 2 * logRatio η := by
  have m := D.isFiniteMeasure_and_ico_one
  rw [D.eq_restrictIco (by have := h.le20; omega)] at m
  have := m.1
  rw [← h.integral_windowInd_eq_logRatio_integral.1, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity)
    (((admissibleWt_windowInd η l).integrable7 m.2.1).const_mul _) (.of_forall fun μ => ?_)
  obtain ⟨le, supp⟩ := h.le201 μ
  by_cases hμ : μ ∈ window η l
  · simpa [windowInd, hμ, sq] using mul_self_le_mul_self (fn235 η l μ).2 le
  · simp [windowInd, hμ, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hμ))]

variable {O : FinSystemVecNe D η l G} (h : Struct39 p η l) (hG : And3 D η l j G) {G' q x : OmegaImpZMod W (j + 1)}
include h hG
theorem lift_one_smul_windowInd (hG' : O.Lift 1 (windowInd η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowInd η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using (O.lift_zero_eq_gt_smul_add_one h hG (1 - α)).box h hG (hG'.smul h hG α)
theorem inner__one_sub_smul (hG' : O.Lift 1 (windowInd η l) G') {α α' : ℝ≥0} (hα : α ≤ 1) (hα' : α' ≤ 1) {E} (hE : IsUniform E) :
    inner_ ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E) ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * logRatio η := by
  have prod : ∀ μ, ((α • windowInd η l) μ * (α' • windowInd η l) μ : ℝ) = α * α' * windowInd η l μ := fun μ => by
    rw [← windowInd_mul_windowInd_eq_windowInd μ]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  rw [(lift_one_smul_windowInd h hG hG' hα).inner__eq h hG (lift_one_smul_windowInd h hG hG' hα') hE]
  simp only [prod]
  rw [integral_const_mul, h.integral_windowInd_eq_logRatio_integral.1]
  push_cast
  ring
theorem nrm_le_mul_mul (hq : O.Lift (upperEndToNNRealDef η l) (fn235 η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : IsUniform E) :
    nrm (q E) ≤ 2 * l * √(n + 1) := by
  have hl : 0 < l := by linarith [h.field51]
  have hn' : (j : ℝ) ≤ n := Nat.cast_le.2 hn
  have w₀ : 0 ≤ logRatio η := by linarith [h.logRatio_le.1, h.zeroLt6]
  have w₁ : logRatio η ≤ 1 := by linarith [h.logRatio_le.2.1, h.ltOneDiv]
  have R : (upperEndToNNRealDef η l * upperEndToNNRealDef η l : ℝ) ≤ (2 * l) ^ 2 := by
    rw [sq]
    exact mul_self_le_mul_self (upperEndToNNRealDef η l).2 (by rw [NSFn2.upperEnd_eq_mul_one h]; nlinarith [h.ltOneDiv])
  have ψ : (η * l / 2) ^ 2 ≤ (2 * l) ^ 2 :=
    pow_le_pow_left₀ (by have := h.zeroLt6; positivity) (by nlinarith [h.ltOneDiv]) 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← inner__eq_nrm_pow2, hq.inner__eq h hG hq hE, mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one]
  refine add_le_add (mul_le_mul R ((mul_le_of_le_one_right j.cast_nonneg w₁).trans hn') (by positivity)
    (sq_nonneg _)) ((integral_mul_restrictIco_le D h).trans ((mul_le_of_le_one_right (sq_nonneg _) w₁).trans ψ))
theorem measurableSet_and_window_subset (hG' : O.Lift 1 (windowInd η l) G') (hx : x = ofRVPDigitZero G ∨ x = G') : ∃ S, MeasurableSet S ∧ window η l ⊆ S ∧
    O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  obtain rfl | rfl := hx
  · refine ⟨Set.univ, .univ, Set.subset_univ _, ?_⟩
    convert (O.lift_one_ofRVP h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨window η l, measurableSet_Ioo, subset_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ window η l <;> simp [windowInd, hμ]
theorem inPolar_eqGt_zeroFinset_eq (hq : O.Lift (upperEndToNNRealDef η l) (fn235 η l) q) {S : Set ℝ} (hS : MeasurableSet S) (hA : window η l ⊆ S)
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂} (hE : IsUniform (paired E₁ E₂)) :
    InPolar (eqGtEq5 p (zeroFinsetZMod p) (fn225 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    zero3 W (fn109 η l) (eqGtEq5 p (zeroFinsetZMod p) (fn225 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      fn225 q (fun E => upperEndToNNRealDef η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.zero_eqGt_zeroFinset_eq h hG hS hA hx
  refine ⟨by simpa using (hx.bigSum_add_one_eqGt h hG hE _ (NSFn2.zeroFinset_card_eq h).ge (NSFn2.zMod_onePoint_zMod_not_mem h)).2 0, (e E₁ E₂ hE).trans ?_⟩
  rw [fn225, fn225, hq'.eq301 h hG hq .rfl (isUniform20 hE _).1.aux165]

end CoreLib.ModP.NSAux15
