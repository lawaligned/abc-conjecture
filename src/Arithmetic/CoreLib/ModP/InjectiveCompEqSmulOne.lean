module

public import Arithmetic.CoreLib.ModP.OneAverageEqSum
public import Arithmetic.CoreLib.ModP.UpdateEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAbsAverageAbs
open MetricCone Finset

variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.totalOf = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}

abbrev fn225 (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  stepAddOne ϑ r (z (σ v)) v

omit [Fintype ι] in
theorem injectiveComp_eq_smul_one (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveCompSmul hM ν ϑ r z σ s = (ϑ • (fn238 hM h (fn225 ϑ r z σ)).eq20 (s, 1)).aux30 (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
theorem injectiveComp_eq_zero (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : injectiveCompSmul hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
theorem injectiveComp_eq_pow_mul (h : Function.Injective (ν ∘ σ)) : injectiveCompPow hM ν ϑ r z σ = ϑ ^ 2 * (fn238 hM h (fn225 ϑ r z σ)).fn179 :=
  dite_eq_left h
omit [Fintype ι] in
theorem injectiveComp_eq_zero2 (h : ¬ Function.Injective (ν ∘ σ)) : injectiveCompPow hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem inner__injectiveComp_eq_sub (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    inner_ u (injectiveCompSmul hM ν ϑ r z σ s) = -(r * ϑ) * u.average + ϑ * inner_ u ((fn238 hM h (fn225 ϑ r z σ)).eq20 (s, 1)) := by
  rw [injectiveComp_eq_smul_one hM h, RFiltration.inner__aux_eq_inner__add_mul_average, inner__smul_eq_mul_inner_2, add_comm]

omit [Fintype ι] in
theorem injectiveComp_average_eq_sub (h : Function.Injective (ν ∘ σ)) (s : K) :
    (injectiveCompSmul hM ν ϑ r z σ s).average = -(r * ϑ) + ϑ * ∑ v, val (fn225 ϑ r z σ v) := by
  have : totalOf (M.Sub Unit) = 1 := hM
  rw [injectiveComp_eq_smul_one hM h, RFiltration.aux_average_eq_average, RFiltration.smul_average_eq_mul, one_average_eq_sum, this, mul_one, add_comm]

omit [Fintype ι] in
theorem nrm_injectiveComp_pow_eq (h : Function.Injective (ν ∘ σ)) (s : K) : nrm (injectiveCompSmul hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (injectiveCompSmul hM ν ϑ r z σ s).average +
      ϑ * (-(r * ϑ) * ∑ v, val (fn225 ϑ r z σ v) + ϑ * nrm ((fn238 hM h (fn225 ϑ r z σ)).eq20 (s, 1)) ^ 2) := by
  rw [← inner__eq_nrm_pow2, inner__injectiveComp_eq_sub hM h, inner__eq_inner_, inner__injectiveComp_eq_sub hM h, one_average_eq_sum, inner__eq_nrm_pow2]

omit [Fintype ι] in
theorem stepSub_injectiveComp_mul (σ : Fin (2 * r) → ι) (s : K) : StepSubEq (injectiveCompSmul hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [injectiveComp_eq_zero hM h]
    exact stepSub_zero_rFiltration (by positivity)
  rw [injectiveComp_eq_smul_one hM h]
  rcases eq_or_ne ϑ 0 with rfl | h6
  · simpa [MetricCone.zero_smul'] using stepSub_zero_rFiltration (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [RFiltration.aux_step_eq_step_sub, RFiltration.smul_step_step h6, sub_self, zero_div, one_step_zero_eq]
  · rw [RFiltration.aux_step_eq_step_sub, RFiltration.smul_step_step h6, one_step_eq_bot]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith

omit [Fintype ι] in
theorem nrm_injectiveComp_le_mul (σ : Fin (2 * r) → ι) (s : K) : nrm (injectiveCompSmul hM ν ϑ r z σ s) ≤ r * ϑ :=
  nrm_le3 hM (by positivity) (stepSub_injectiveComp_mul hM σ s)

omit [Fintype ι] in
theorem nrm_injectiveComp_pow_add (h : Function.Injective (ν ∘ σ)) (s : K) :
    nrm (injectiveCompSmul hM ν ϑ r z σ s) ^ 2 + injectiveCompPow hM ν ϑ r z σ ≤ -(r * ϑ) * (injectiveCompSmul hM ν ϑ r z σ s).average +
      ϑ * ∑ v, inner_ (RFiltration.indic (fn225 ϑ r z σ v)) (injectiveCompSmul hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (nrm_one_pow_add hM h (fn225 ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [nrm_injectiveComp_pow_eq hM h, injectiveComp_eq_pow_mul hM h, inner__injectiveComp_eq_sub hM h, RFiltration.indic_average_eq, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith

omit [Fintype ι] in
theorem dist_injectiveComp_update_injectiveComp (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (injectiveCompSmul hM ν ϑ r z (Function.update σ v i) s) (injectiveCompSmul hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [injectiveComp_eq_smul_one hM h, injectiveComp_eq_smul_one hM h', RFiltration.dist_aux_eq_dist2, MetricCone.distSmulEq, mul_comm]
  refine mul_le_mul_of_nonneg_right (dist_one_le hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [fn225, Function.update_of_ne hw]

open Classical in
def fn136 (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem inner__indic_injectiveComp_update (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    inner_ (RFiltration.indic U) (injectiveCompSmul hM ν ϑ r z (Function.update σ v i) s) - inner_ (RFiltration.indic U) (injectiveCompSmul hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * fn136 ν (Function.update σ v i) + r * ϑ * fn136 ν σ := by
  have hm : totalOf (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((abs_inner__indic_abs hm U _).trans (nrm_injectiveComp_le_mul hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((abs_inner__indic_abs hm U _).trans
    (nrm_injectiveComp_le_mul hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [fn136, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (inner__sub_inner__le_nrm_mul_dist _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (nrm_indic_le_one hm U)).trans
      (dist_injectiveComp_update_injectiveComp hM v i h h' s))
  · rw [injectiveComp_eq_zero hM h', inner__zero_eq_zero3]; linarith
  · rw [injectiveComp_eq_zero hM h, inner__zero_eq_zero3]; linarith
  · rw [injectiveComp_eq_zero hM h, injectiveComp_eq_zero hM h', inner__zero_eq_zero3]; linarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem fin_mul_imp_le (hν : Pred16 ν π) : (𝔼 σ : Fin (2 * r) → ι, fn136 ν σ) ≤ 2 * r ^ 2 * π := by
  refine (fin_imp_injective_comp hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem fin_mul_imp_inner_ (hν : Pred16 ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (inner_ (RFiltration.indic (fn225 ϑ r z σ v)) (injectiveCompSmul hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, inner_ (RFiltration.indic (stepAddOne ϑ r (z i) v)) (injectiveCompSmul hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (inner_ (RFiltration.indic (stepAddOne ϑ r (z i) v)) (injectiveCompSmul hM ν ϑ r z (Function.update σ v i) (ν i)) -
        inner_ (RFiltration.indic (stepAddOne ϑ r (z i) v)) (injectiveCompSmul hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * fn136 ν (Function.update σ v i) + r * ϑ * fn136 ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => inner__indic_injectiveComp_update hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    update_eq (fn136 ν) v] at step
  rw [expect_sub_distrib, ← update_eq _ v]
  simp only [fn225, Function.update_self]
  have := mul_le_mul_of_nonneg_left (fin_mul_imp_le (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith

def subSub (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  nrm (injectiveCompSmul hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, inner_ (z i) (injectiveCompSmul hM ν ϑ r z σ (ν i))) + injectiveCompPow hM ν ϑ r z σ

omit [Nonempty ι] in
theorem subSub_eq_zero (h : ¬ Function.Injective (ν ∘ σ)) : subSub hM ν ϑ r z σ = 0 := by
  simp [subSub, injectiveComp_eq_zero hM h, injectiveComp_eq_zero2 hM h, inner__zero_eq_zero3, nrm_zero_eq_zero]

theorem subSub_le_mul_sum (h6 : 0 < ϑ) (hz : ∀ i, StepEqStepMulDiv (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    subSub hM ν ϑ r z σ ≤ ϑ * ∑ v, (inner_ (RFiltration.indic (fn225 ϑ r z σ v)) (injectiveCompSmul hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, inner_ (RFiltration.indic (stepAddOne ϑ r (z i) v)) (injectiveCompSmul hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [subSub_eq_zero hM h, injectiveComp_eq_zero hM h, inner__zero_eq_zero3]
  have key := nrm_injectiveComp_pow_add hM (ϑ := ϑ) (z := z) h 0
  have fn130 : ∀ i, inner_ (z i) (injectiveCompSmul hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (injectiveCompSmul hM ν ϑ r z σ 0).average +
      ϑ * ∑ v, inner_ (RFiltration.indic (stepAddOne ϑ r (z i) v)) (injectiveCompSmul hM ν ϑ r z σ (ν i)) := fun i => by
    rw [inner__eq_sub_mul_average_add_mul h6 (hz i), injectiveComp_average_eq_sub hM h, injectiveComp_average_eq_sub hM h]
    rfl
  simp only [subSub, fn130, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith

theorem fin_mul_imp_subSub (h6 : 0 < ϑ) (hν : Pred16 ν π) (hz : ∀ i, StepEqStepMulDiv (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, subSub hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => subSub_le_mul_sum hM h6 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => fin_mul_imp_inner_ hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring

end CoreLib.ModP.NSAbsAverageAbs
