module

public import Arithmetic.CoreLib.ModP.InjectiveCompSmul
import Arithmetic.CoreLib.ModP.DistInjectiveCompPushforwardDefPowOf

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone NSAbsAverageAbs
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {ι : Type} [Fintype ι]

variable [Nonempty ι] (hM : M.totalOf = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem zero_le_injectiveComp2 (σ) : 0 ≤ injectiveCompPow hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [injectiveComp_eq_pow_mul hM h]
    exact mul_nonneg (sq_nonneg _) (zero_le55 _)
  · rw [injectiveComp_eq_zero2 hM h]
omit [Nonempty ι] in
theorem stepSub_injectiveComp_mul2 (σ s) : StepSubEq (injectiveCompSmul hM ν ϑ r z σ s) (r * ϑ) := stepSub_injectiveComp_mul hM σ s
omit [Nonempty ι] in
theorem nrm_injectiveComp_eq_nrm (σ s s') : nrm (injectiveCompSmul hM ν ϑ r z σ s) = nrm (injectiveCompSmul hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _)]
    simp only [nrm_injectiveComp_pow_eq hM h, injectiveComp_average_eq_sub hM h, nrm_one_pow_eq_limUnder]
  · rw [injectiveComp_eq_zero hM h, injectiveComp_eq_zero hM h]
omit [Nonempty ι] in
theorem inner__le_inner__injectiveComp (h6 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : StepEqStepMulDiv z₀ ϑ (r * ϑ)) (hu : ∀ i a, inner_ (RFiltration.indic ((z i).step a)) u = inner_ (RFiltration.indic (z₀.step a)) u) (s : K) :
    inner_ z₀ u ≤ inner_ (injectiveCompSmul hM ν ϑ r z σ s) u := by
  have pos := ProjLine.aux9 (eqPtMatrixOnePoint _ h (fn225 ϑ r z σ)) _ (ne_zero34 s) u
  rw [inner__eq_sub_mul_average_add_mul h6 h₀, inner__eq_inner_ (injectiveCompSmul hM ν ϑ r z σ s), inner__injectiveComp_eq_sub hM h, inner__eq_inner_ u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] in
theorem injectiveComp_average_eq_average (h6 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : StepEqStepMulDiv z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (injectiveCompSmul hM ν ϑ r z σ s).average = z₀.average := by
  have hm : totalOf (M.Sub Unit) = 1 := hM
  have fn130 := inner__eq_sub_mul_average_add_mul h6 h₀ (RFiltration.const 1)
  simp only [RFiltration.eq163, inner__eq_inner_ _ (RFiltration.const 1), RFiltration.inner__const_eq_mul, RFiltration.indic_average_eq, hm, one_mul, mul_one] at fn130
  rw [injectiveComp_average_eq_sub hM h, fn130]
  simp only [fn225, stepAddOne, hu]
  rfl

private theorem aux137 {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith

private theorem mul_pow_mul_le {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ

theorem fin_mul_imp_nrm (h6 : 0 < ϑ) (hν : Pred16 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, StepEqStepMulDiv (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (nrm (injectiveCompSmul hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, inner_ (z i) (injectiveCompSmul hM ν ϑ r z σ (ν i))) + injectiveCompPow hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (fin_mul_imp_subSub hM h6 hν hz).trans (aux137 (by norm_num) (zero_le54 hν) hπ)
theorem dist_injectiveComp_pushforwardDef_pow (L : ValLatticeTotalOfEq M hM) (h6 : 0 < ϑ) (hν : Pred16 ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, StepEqStepMulDiv (z i) ϑ (r * ϑ)) {ξ : RFiltration L.S} (hξ : L.NeAndNe ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveCompSmul hM ν ϑ r z σ s) (L.pushforwardDefRFiltration s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := zero_le54 hν
  have hπ₁ := mul_pow_mul_le one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := dist_injectiveComp_pushforwardDef_pow_of_exists h6 hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (aux137 (by norm_num) hπ₀ hπ), h₂⟩

section Compare
variable {N : FinSystem.{0} K} (hN : N.totalOf = 1) (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
  (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A)

omit [Infinite K] in
private theorem dist_eq_dist13 (x y : M.F) : dist (FinSystem.fn101 φ hφ x) (FinSystem.fn101 φ hφ y) = dist x y :=
  RFiltration.dist_pushforward_eq_dist2 _ _ _ (map_inf (φ.app Unit)) x y

omit [Fintype ι] [Nonempty ι] in
private theorem injectiveComp_eq_gt_eq (h6 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveCompSmul hN ν ϑ r (fun i => FinSystem.fn101 φ hφ (z i)) σ s = FinSystem.fn101 φ hφ (injectiveCompSmul hM ν ϑ r z σ s) := by
  have hom := ProjLine.eq560 φ hφ (eqPtMatrixOnePoint _ h (fn225 ϑ r z σ))
    (eqPtMatrixOnePoint _ h (fn225 ϑ r (fun i => FinSystem.fn101 φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [injectiveComp_eq_smul_one hN h, injectiveComp_eq_smul_one hM h, hom]
    ext1
    funext a
    simp only [FinSystem.fn101, RFiltration.aux_step_eq_step_sub, RFiltration.smul_step_step h6.ne', RFiltration.pushforward_step_eq_step]
  · ext1
    funext a
    change (RFiltration.indic (φ.app Unit (fn225 ϑ r z σ v))).step a = φ.app Unit ((RFiltration.indic (fn225 ϑ r z σ v)).step a)
    simp only [RFiltration.indic_step_eq_le]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]

omit [Field K] [Infinite K] in
private theorem aux355 (hν : Pred16 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := mul_pow_mul_le two_ne_zero (by norm_num) (zero_le54 hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * fn136 ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, fn136 ν σ) ≤ 1 / 4 := (fin_mul_imp_le hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [fn136, h] using hσ⟩
  · simp only [fn136, h, ite_false] at hσ
    linarith [h₀ σ]

private theorem dist_pushforwardDef_field_le_mul_sqrt_mul (L : ValLatticeTotalOfEq M hM) (L' : ValLatticeTotalOfEq N hN) (h6 : 0 < ϑ) (hν : Pred16 ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, StepEqStepMulDiv (z i) ϑ (r * ϑ))
    (hz' : ∀ i, StepEqStepMulDiv (FinSystem.fn101 φ hφ (z i)) ϑ (r * ϑ)) {ξ : RFiltration L.S} {field47 : RFiltration L'.S} (hξ : L.NeAndNe ν ϑ z ξ)
    (h8 : L'.NeAndNe ν ϑ (fun i => FinSystem.fn101 φ hφ (z i)) field47) (s : K) :
    dist (FinSystem.fn101 φ hφ (L.pushforwardDefRFiltration s ξ)) (L'.pushforwardDefRFiltration s field47) ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := dist_injectiveComp_pushforwardDef_pow hM L h6 hν hπ hz hξ
  obtain ⟨e', x2, e₁', e₂'⟩ := dist_injectiveComp_pushforwardDef_pow hN L' h6 hν hπ hz' h8
  obtain ⟨σ, h, hσ⟩ := aux355 hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (x2 σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← dist_eq_dist13 φ hφ] at h₁
  rw [injectiveComp_eq_gt_eq hM hN φ hφ h6 h] at h₂
  refine (dist_triangle_left _ _ (FinSystem.fn101 φ hφ (injectiveCompSmul hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (FinSystem.fn101 φ hφ (injectiveCompSmul hM ν ϑ r z σ s)) (FinSystem.fn101 φ hφ (L.pushforwardDefRFiltration s ξ)) -
    dist (FinSystem.fn101 φ hφ (injectiveCompSmul hM ν ϑ r z σ s)) (L'.pushforwardDefRFiltration s field47))]
end Compare

omit hM in
private theorem neAnd_eq_gt_aux {hM : M.totalOf = 1} (L : ValLatticeTotalOfEq M hM) (h6 : (0 : ℝ) < ϑ) (hν : Pred16 ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, StepSubEq (z i) R) {ξ : RFiltration L.S}
    (hξ : L.NeAndNe ν ϑ z ξ) : ∃ ζ, L.NeAndNe ν ϑ (fun i => (z i).aux26 ϑ 0 h6) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : totalOf (M.Sub Unit) = 1 := hM
  have hπ₀ := zero_le54 hν
  have hπ₁ := mul_pow_mul_le one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.aux291 hν h6 (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (stepEq_aux_zero_mul h6 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.subLe hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) h6 (z i)

theorem dist_pushforwardDef_field_le {N : FinSystem.{0} K} (hN : N.totalOf = 1) (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) (L : ValLatticeTotalOfEq M hM) (L' : ValLatticeTotalOfEq N hN)
    (h6 : 0 < ϑ) (hν : Pred16 ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, StepSubEq (z i) R) {ξ : RFiltration L.S} {field47 : RFiltration L'.S} (hξ : L.NeAndNe ν ϑ z ξ)
    (h8 : L'.NeAndNe ν ϑ (fun i => FinSystem.fn101 φ hφ (z i)) field47) (s : K) :
    dist (FinSystem.fn101 φ hφ (L.pushforwardDefRFiltration s ξ)) (L'.pushforwardDefRFiltration s field47) ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := h6
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, StepSubEq (FinSystem.fn101 φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := neAnd_eq_gt_aux L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := neAnd_eq_gt_aux L' pos hν hπ hr' hz' h8
  have fn130 := dist_pushforwardDef_field_le_mul_sqrt_mul hM hN φ hφ L L' h6 hν hπ (by exact_mod_cast hr₁)
    (fun i => stepEq_aux_zero_mul pos (hz i) hr') (fun i => stepEq_aux_zero_mul pos (hz' i) hr') hζ hζ' s
  have h₁ := (dist_eq_dist13 φ hφ _ _).trans_le ((L.dist_pushforwardDef_le_dist s ξ ζ).trans d)
  have h₂ := (L'.dist_pushforwardDef_le_dist s field47 ζ').trans d'
  have h₃ := dist_triangle4_right (FinSystem.fn101 φ hφ (L.pushforwardDefRFiltration s ξ)) (L'.pushforwardDefRFiltration s field47) (FinSystem.fn101 φ hφ (L.pushforwardDefRFiltration s ζ)) (L'.pushforwardDefRFiltration s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith

end CoreLib.ModP
