module

public import Arithmetic.CoreLib.ModP.InjectiveCompEqSmulOne

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAbsAverageAbs
open MetricCone Finset

theorem integral_le_integral_toReal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞) (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) :
    ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.1]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono hg ((setLIntegral_le_lintegral _ _).trans (lintegral_mono h)))

variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {hM : M.totalOf = 1} (L : ValLatticeTotalOfEq M hM)

theorem pushforwardDef_average_eq_average (s : K) (ξ : RFiltration L.S) : (L.pushforwardDefRFiltration s ξ).average = ξ.average := RFiltration.pushforward_average_eq_average _ _ _ ξ

theorem aux345 {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : RFiltration L.S, (∀ s, L.pushforwardDefRFiltration s H = (fn238 hM hc U).eq20 (s, 1)) ∧ L.integralStepTheorem H ≤ ENNReal.ofReal (fn238 hM hc U).fn179 ∧
      ∀ (ξ : RFiltration L.S) (R : ℝ), 0 ≤ R → StepSubEq ξ R → L.integralStepTheorem ξ ≠ ∞ →
        ∑ v, inner_ (RFiltration.indic (U v)) (L.pushforwardDefRFiltration (c v) ξ) - (L.integralStepTheorem ξ).toReal ≤ inner_ ξ H := by
  obtain ⟨H, h6, x2, x3⟩ := L.hn (eqPtMatrixOnePoint c hc U)
  have ev : ∀ s, L.pushforwardDefRFiltration s H = (fn238 hM hc U).eq20 (s, 1) := fun s => RFiltration.ext (funext (h6 s))
  refine ⟨H, ev, x2, fun ξ R hR hξ fin => ?_⟩
  have mean : H.average = ∑ v, val (U v) := by rw [← pushforwardDef_average_eq_average L 0, ev, one_average_eq_sum]
  have node : ∀ v, inner_ (RFiltration.indic (U v)) (L.pushforwardDefRFiltration (c v) ξ) =
      -R * val (U v) + ∫ a in -R..R, inner_ (RFiltration.indic ((L.pushforwardDefRFiltration (c v) ξ).step a)) (RFiltration.indic (U v)) := fun v => by
    have := (L.stepSub_pushforwardDef_iff_stepSub (c v)).2 hξ
    rw [inner__eq_inner_, RFiltration.inner__eq_sub_mul hR this.1 this.2, RFiltration.indic_average_eq]
  have integralIn := fun v => RFiltration.intervalIntegrable_eq_gt_inner_ (L.pushforwardDefRFiltration (c v) ξ) (RFiltration.indic (U v)) (-R) R
  have x4 := RFiltration.intervalIntegrable_eq_gt_inner_ ξ H (-R) R
  have integralIn5 : IntervalIntegrable (fun a => ∑ v, inner_ (RFiltration.indic ((L.pushforwardDefRFiltration (c v) ξ).step a)) (RFiltration.indic (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => integralIn v).congr fun a _ => by simp
  have key := integral_le_integral_toReal (by linarith) (integralIn5.sub x4) fin fun a => by
    rcases eq_or_ne (L.dg (ξ.step a)) ∞ with h | h
    · rw [h]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := x3 U c (fun _ => rfl) (fun _ => rfl) _ h
    simp only [RFiltration.inner__indic_eq, inf_comm _ (U _)]
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub integralIn5 x4, intervalIntegral.integral_finsetSum fun v _ => integralIn v] at key
  rw [RFiltration.inner__eq_sub_mul hR hξ.1 hξ.2, mean]
  simp only [node, sum_add_distrib, ← mul_sum, ValLatticeTotalOfEq.integralStepTheorem]
  linarith

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {ξ : RFiltration L.S}

def subMulAverage (L : ValLatticeTotalOfEq M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : RFiltration L.S) (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.average + ϑ * (∑ v, inner_ (RFiltration.indic (fn225 ϑ r z σ v)) (L.pushforwardDefRFiltration (ν (σ v)) ξ) - (L.integralStepTheorem ξ).toReal)

theorem fin_mul_imp_subMul (h8 : 0 < ϑ) (hz : ∀ i, StepEqStepMulDiv (z i) ϑ (r * ϑ)) (ξ : RFiltration L.S) :
    (𝔼 σ : Fin (2 * r) → ι, subMulAverage L ν ϑ r z ξ σ) = L.inner_SubMul ν ϑ z ξ := by
  have coord : ∀ v, (𝔼 σ : Fin (2 * r) → ι, inner_ (RFiltration.indic (fn225 ϑ r z σ v)) (L.pushforwardDefRFiltration (ν (σ v)) ξ)) =
      𝔼 i, inner_ (RFiltration.indic (stepAddOne ϑ r (z i) v)) (L.pushforwardDefRFiltration (ν i) ξ) := fun v =>
    imp_eq (fun i => inner_ (RFiltration.indic (stepAddOne ϑ r (z i) v)) (L.pushforwardDefRFiltration (ν i) ξ)) v
  have fn130 : ∀ i, inner_ (z i) (L.pushforwardDefRFiltration (ν i) ξ) =
      -(r * ϑ) * ξ.average + ϑ * ∑ v, inner_ (RFiltration.indic (stepAddOne ϑ r (z i) v)) (L.pushforwardDefRFiltration (ν i) ξ) := fun i => by
    rw [inner__eq_sub_mul_average_add_mul h8 (hz i), pushforwardDef_average_eq_average]
    rfl
  simp only [subMulAverage, ValLatticeTotalOfEq.inner_SubMul, fn130, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_sum_comm, coord]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem subMul_le_mul_pow (hξ : StepSubEq ξ (r * ϑ)) (σ : Fin (2 * r) → ι) : subMulAverage L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : totalOf (M.Sub Unit) = 1 := hM
  have h₀ : (0 : ℝ) ≤ r * ϑ := by positivity
  have nrm := nrm_le3 L.totalOfEqOne h₀ hξ
  have mean := (abs_le.1 ((abs_average_abs_le L.totalOfEqOne ξ).trans nrm)).1
  have eq33 := sum_le_card_nsmul univ (fun v => inner_ (RFiltration.indic (fn225 ϑ r z σ v)) (L.pushforwardDefRFiltration (ν (σ v)) ξ)) (r * ϑ)
    fun v _ => (le_abs_self _).trans ((abs_inner__indic_abs hm _ _).trans ((L.nrm_pushforwardDef_eq_nrm _ ξ).trans_le nrm))
  rw [card_fin, nsmul_eq_mul] at eq33
  push_cast at eq33
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_self _ (L.integralStepTheorem ξ).toReal_nonneg).trans eq33) ϑ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left mean h₀
  rw [subMulAverage]
  linarith

theorem stepSub_mul2 (h8 : 0 < ϑ) (hν : Pred16 ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, StepSubEq (z i) (r * ϑ))
    (hξ : L.NeAndNe ν ϑ z ξ) : StepSubEq ξ (r * ϑ) := by
  obtain ⟨field47, h', range⟩ := L.aux291 hν (show (0 : ℝ) < ϑ from h8) (R := r * ϑ) (by positivity)
    (by nlinarith [ϑ.coe_nonneg]) z hz
  have : dist ξ field47 ≤ 0 := by simpa using hξ.subLe h'
  rwa [dist_le_zero.1 this]

theorem pushforwardDef_eq_injectiveComp_and (hξ : L.NeAndNe ν ϑ z ξ) (range : StepSubEq ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : RFiltration L.S, (∀ s, L.pushforwardDefRFiltration s Ξ = injectiveCompSmul hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ subSub hM ν ϑ r z σ + nrm ξ ^ 2 - subMulAverage L ν ϑ r z ξ σ := by
  obtain ⟨H, h6, x2, x3⟩ := aux345 L h (fn225 ϑ r z σ)
  have ev : ∀ s, L.pushforwardDefRFiltration s ((ϑ • H).aux30 (-(r * ϑ))) = injectiveCompSmul hM ν ϑ r z σ s := fun s => by
    rw [L.pushforwardDef_aux_eq_pushforwardDef, L.pushforwardDef_smul_eq_smul, h6, injectiveComp_eq_smul_one hM h]
  refine ⟨_, ev, ?_⟩
  have eqGtZeroModP : L.integralStepTheorem H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top x2
  have h9 : L.integralStepTheorem ((ϑ • H).aux30 (-(r * ϑ))) = ϑ * L.integralStepTheorem H := by rw [L.integralStep_aux_eq_integralStep, L.integralStep_smul_eq_mul]
  have up := hξ.innerSub_le_inner_2 (ζ := (ϑ • H).aux30 (-(r * ϑ))) (h9 ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top eqGtZeroModP)
  have dg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (zero_le55 _) x2) (sq_nonneg (ϑ : ℝ))
  have low := mul_le_mul_of_nonneg_left (x3 ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have prod : inner_ ((ϑ • H).aux30 (-(r * ϑ))) ξ = ϑ * inner_ ξ H + -(r * ϑ) * ξ.average := by
    rw [RFiltration.inner__aux_eq_inner_, inner__smul_eq_mul_inner_, inner__eq_inner_]
  simp only [ValLatticeTotalOfEq.inner_SubMul, ev, h9, ENNReal.toReal_mul, ENNReal.coe_toReal] at up
  simp only [Function.comp] at low
  rw [dist_pow_eq_pow_add, subSub, ← ev 0, L.nrm_pushforwardDef_eq_nrm, injectiveComp_eq_pow_mul hM h, subMulAverage]
  linarith

theorem dist_injectiveComp_pushforwardDef_pow_of_exists (h8 : 0 < ϑ) (hν : Pred16 ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, StepEqStepMulDiv (z i) ϑ (r * ϑ))
    (hξ : L.NeAndNe ν ϑ z ξ) : ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveCompSmul hM ν ϑ r z σ s) (L.pushforwardDefRFiltration s ξ) ^ 2 ≤ err σ := by
  have range := stepSub_mul2 h8 hν hπ (fun i => (hz i).2) hξ
  have imp2 : ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveCompSmul hM ν ϑ r z σ s) (L.pushforwardDefRFiltration s ξ) ^ 2 ≤
      subSub hM ν ϑ r z σ + nrm ξ ^ 2 - subMulAverage L ν ϑ r z ξ σ := fun σ h s => by
    obtain ⟨Ξ, ev, x4⟩ := pushforwardDef_eq_injectiveComp_and hξ range h
    rw [← ev]
    exact (pow_le_pow_left₀ dist_nonneg (L.dist_pushforwardDef_le_dist s Ξ ξ) 2).trans x4
  refine ⟨fun σ => subSub hM ν ϑ r z σ + nrm ξ ^ 2 - subMulAverage L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * fn136 ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · simpa [fn136, h] using (sq_nonneg _).trans (imp2 σ h 0)
    · have := subMul_le_mul_pow (ν := ν) (z := z) range σ
      simp only [fn136, h, ite_false, subSub_eq_zero hM h]
      linarith [sq_nonneg (nrm ξ)]
  · simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, fin_mul_imp_subMul h8 hz,
      hξ.innerSub_eq_nrm_pow]
    have h₁ := fin_mul_imp_subSub hM h8 hν hz
    have h₂ := mul_le_mul_of_nonneg_left (fin_mul_imp_le (r := r) hν) (show (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2 by positivity)
    linarith
  · simpa [fn136, h] using imp2 σ h s

end CoreLib.ModP.NSAbsAverageAbs
