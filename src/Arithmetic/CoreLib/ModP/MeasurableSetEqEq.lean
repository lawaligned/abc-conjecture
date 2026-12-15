module

public import Arithmetic.CoreLib.ModP.ImpGeZeroDivMeasurable
import Arithmetic.CoreLib.NSEq.Lemmas

@[expose] public section

open scoped NNReal
noncomputable section
namespace CoreLib.ModP.ImpGeZeroDivMeasurable
variable {p : ℕ}

theorem measurable_indicator_one_and (γ : ImpGeZeroDivMeasurable (p := p)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)
def on (γ : ImpGeZeroDivMeasurable (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : ImpGeZeroDivMeasurable (p := p) := ⟨_, measurable_indicator_one_and γ hA⟩
theorem measurable_toNNReal_and_bddAbove : Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_real_toNNReal, p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_iff_le_coe.2 hμ.2.le
protected def fn177 : ImpGeZeroDivMeasurable (p := p) := ⟨_, measurable_toNNReal_and_bddAbove⟩
def eqEq6 (γ : ImpGeZeroDivMeasurable (p := p)) (n : ℤ) : Set ℝ := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem measurableSet_eqEq (γ : ImpGeZeroDivMeasurable (p := p)) (n : ℤ) : MeasurableSet (γ.eqEq6 n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem one_lt2 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
theorem le_eqZero_and_eqZero_lt_mul (ht : 0 < t) (hμ : 0 < μ) : t ≤ eqZeroMul p t μ ∧ eqZeroMul p t μ < p * t := by
  rw [eqZeroMul, ite_eq_right ht.ne']
  exact NSEq2.mem61 one_lt2 ht hμ
theorem le_eqZero_and_eqZero (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ eqZeroMul p t μ ∧ eqZeroMul p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [eqZeroMul]
  · exact ⟨(le_eqZero_and_eqZero_lt_mul ht hμ).1, (le_eqZero_and_eqZero_lt_mul ht hμ).2.le⟩
theorem eqZero_eq_mul_pow2 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    eqZeroMul p t μ = μ * (p : ℝ) ^ n := by
  rw [eqZeroMul, ite_eq_right ht.ne', NSEq2.eq301 one_lt2 hμ (NSEq2.mem61 one_lt2 ht hμ) h]
theorem eqZero_eq_eqZero2 (ht : 0 < t) (hμ : 0 < μ) : eqZeroMul p (eqZeroMul p t μ) μ = eqZeroMul p t μ := by
  have h := ht.trans_le (le_eqZero_and_eqZero_lt_mul (p := p) ht hμ).1
  rw [eqZeroMul, ite_eq_right ht.ne'] at h
  nth_rw 2 3 [eqZeroMul]
  rw [ite_eq_right ht.ne']
  exact eqZero_eq_mul_pow2 h hμ ⟨le_rfl, lt_mul_of_one_lt_left h one_lt2⟩
theorem eqZero_eq_eqZero_or {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    eqZeroMul p t' μ = eqZeroMul p t μ ∨ eqZeroMul p t' μ = p * eqZeroMul p t μ := by
  have hp := one_lt2 (p := p)
  obtain ⟨h₁, h₂⟩ := le_eqZero_and_eqZero_lt_mul (p := p) ht hμ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, eqZeroMul p t μ = μ * (p : ℝ) ^ n := ⟨_, ite_eq_right ht.ne'⟩
  rw [hn] at h₁ h₂ ⊢
  rcases le_or_gt t' (μ * (p : ℝ) ^ n) with h₃ | h₃
  · exact .inl (eqZero_eq_mul_pow2 (ht.trans h) hμ ⟨h₃, by nlinarith⟩)
  · have e : p * (μ * (p : ℝ) ^ n) = μ * (p : ℝ) ^ (n + 1) := by rw [zpow_add_one₀ (by linarith)]; ring
    exact .inr ((eqZero_eq_mul_pow2 (ht.trans h) hμ (by rw [← e]; constructor <;> nlinarith)).trans e.symm)

variable (γ : ImpGeZeroDivMeasurable (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
theorem defFact_one_eq_eqZero : (γ.defFactPrime.1 μ : ℝ) = eqZeroMul p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).2.trans (le_eqZero_and_eqZero (γ.1 μ).2 (one_pos.trans_le hμ.1)).1)
theorem one_le_defFact_one : γ.1 μ ≤ γ.defFactPrime.1 μ := by
  rw [← NNReal.coe_le_coe, γ.defFact_one_eq_eqZero hμ]
  exact (le_eqZero_and_eqZero (γ.1 μ).2 (one_pos.trans_le hμ.1)).1
theorem mul_le_one_mul : γ.defFactPrime.1 μ ≤ p * γ.1 μ := by
  rw [← NNReal.coe_le_coe, γ.defFact_one_eq_eqZero hμ]
  exact (le_eqZero_and_eqZero (γ.1 μ).2 (one_pos.trans_le hμ.1)).2
theorem defFact_one_eq_zero : γ.defFactPrime.1 μ = 0 ∨ ∃ n : ℤ, γ.defFactPrime.1 μ = μ * (p : ℝ) ^ n := by
  rw [← NNReal.coe_eq_zero, γ.defFact_one_eq_eqZero hμ, eqZeroMul]
  split_ifs
  exacts [.inl rfl, .inr ⟨_, rfl⟩]
theorem defEq_one_eq_max : (γ.defEqSmulAdd.1 μ : ℝ) = max (eqZeroMul p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  rw [← γ.defFact_one_eq_eqZero hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (_ - ((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ)) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem smulAdd_one_eq_max : (γ.smulAddOne.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - eqZeroMul p (γ.1 μ) μ) 0 := by
  rw [← γ.defFact_one_eq_eqZero hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) - _) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem smulAdd_one_sub_defEq : (γ.smulAddOne.1 μ - γ.defEqSmulAdd.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - eqZeroMul p (γ.1 μ) μ := by
  rw [γ.smulAdd_one_eq_max hμ, γ.defEq_one_eq_max hμ, ← neg_sub ((p + 1) * (γ.1 μ : ℝ) / 2), max_zero_sub_max_neg_zero_eq_self]
omit hμ in
theorem smulAdd_one_mul_defEq (μ : ℝ) : γ.smulAddOne.1 μ * γ.defEqSmulAdd.1 μ = 0 := by
  rcases le_total ((γ.smul ((p + 1) / 2)).1 μ) (γ.defFactPrime.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)
theorem defEq_one_add_smulAdd : (γ.defEqSmulAdd.1 μ + γ.smulAddOne.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - eqZeroMul p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.smulAddOne.1 μ * γ.defEqSmulAdd.1 μ : ℝ) = 0 := by exact_mod_cast γ.smulAdd_one_mul_defEq μ
  rw [← γ.smulAdd_one_sub_defEq hμ]
  linarith
theorem aux374 : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.defEqSmulAdd.1 μ = 2 * γ.defFactPrime.1 μ + 2 * γ.smulAddOne.1 μ := by
  have h := γ.smulAdd_one_sub_defEq hμ
  rw [← γ.defFact_one_eq_eqZero hμ] at h
  apply NNReal.coe_injective
  push_cast
  linarith
omit hμ in
theorem mul_defEq_one_le (μ : ℝ) : 2 * γ.defEqSmulAdd.1 μ ≤ ((p : ℝ≥0) + 2) * γ.defFactPrime.1 μ :=
  mul_le_mul' le_add_self tsub_le_self
theorem mul_smulAdd_one_le : 2 * γ.smulAddOne.1 μ ≤ ((p : ℝ≥0) + 2) * γ.defFactPrime.1 μ :=
  calc 2 * γ.smulAddOne.1 μ ≤ 2 * (((p : ℝ≥0) + 1) / 2 * γ.1 μ) := mul_le_mul' le_rfl tsub_le_self
    _ = ((p : ℝ≥0) + 1) * γ.1 μ := by field_simp
    _ ≤ _ := mul_le_mul' (by gcongr; exact one_le_two) (γ.one_le_defFact_one hμ)

end CoreLib.ModP.ImpGeZeroDivMeasurable
