import Arithmetic.ExplicitBounds.SubspaceTheorem.OneVariableDef
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Split
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

private def filterEqGtNotOne (α : Mon fun _ : Fin N => m + 1) : Mon fun _ : Fin N => m + 1 :=
  α.filter fun v => ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)

private def symmEqGtOneVariableVariable (α : Mon fun _ : Fin N => m + 1) : Mon fun _ : Fin 2 => m + 1 :=
  Finsupp.equivFunOnFinite.symm fun w => α (oneVariableDef m j₁ j₂ w)

variable {m j₁ j₂}

private theorem symmEq_eq_oneVariable (α : Mon fun _ : Fin N => m + 1) (w : VarT fun _ : Fin 2 => m + 1) :
    symmEqGtOneVariableVariable m j₁ j₂ α w = α (oneVariableDef m j₁ j₂ w) := rfl

private theorem symmEq_add_eq_symmEq (α β : Mon fun _ : Fin N => m + 1) :
    symmEqGtOneVariableVariable m j₁ j₂ (α + β) = symmEqGtOneVariableVariable m j₁ j₂ α + symmEqGtOneVariableVariable m j₁ j₂ β := by
  ext w
  simp only [symmEq_eq_oneVariable, Finsupp.coe_add, Pi.add_apply]

private theorem symmEq_zero_mon_fin : symmEqGtOneVariableVariable m j₁ j₂ (0 : Mon fun _ : Fin N => m + 1) = 0 := by
  ext w
  simp only [symmEq_eq_oneVariable, Finsupp.coe_zero, Pi.zero_apply]

private theorem filterEq_add_eq_filterEq (α β : Mon fun _ : Fin N => m + 1) :
    filterEqGtNotOne m j₁ j₂ (α + β) = filterEqGtNotOne m j₁ j₂ α + filterEqGtNotOne m j₁ j₂ β := by
  unfold filterEqGtNotOne
  exact Finsupp.filter_add

private theorem filterEq_zero_mon_fin : filterEqGtNotOne m j₁ j₂ (0 : Mon fun _ : Fin N => m + 1) = 0 := by
  unfold filterEqGtNotOne
  exact Finsupp.filter_zero _

private theorem oneVariable_zero_one_eq (v : VarT fun _ : Fin N => m + 1) (h : v.1.1 = j₁) :
    oneVariableDef m j₁ j₂ ⟨(0, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [oneVariableDef, h]) rfl)

private theorem oneVariable_one_eq (v : VarT fun _ : Fin N => m + 1) (h : v.1.1 = j₂) :
    oneVariableDef m j₁ j₂ ⟨(1, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [oneVariableDef, h]) rfl)

private theorem oneVariable_one_eq_or (w : VarT fun _ : Fin 2 => m + 1) :
    (oneVariableDef m j₁ j₂ w).1.1 = j₁ ∨ (oneVariableDef m j₁ j₂ w).1.1 = j₂ := by
  obtain ⟨⟨i, l⟩, hl⟩ := w
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · left; simp [oneVariableDef]
  · right; simp [oneVariableDef]

private theorem injective_oneVariable (h12 : j₁ ≠ j₂) : Function.Injective (oneVariableDef m j₁
    j₂) := by
  rintro ⟨⟨i, l⟩, hl⟩ ⟨⟨i', l'⟩, hl'⟩ h
  have h1 : ![j₁, j₂] i = ![j₁, j₂] i' := congrArg (fun v => v.1.1) h
  have h2 : l = l' := congrArg (fun v => v.1.2) h
  subst h2
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i <;>
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i' <;>
  first
  | rfl
  | exact absurd (by simpa using h1) h12
  | exact absurd (by simpa using h1.symm) h12

private theorem symmEq_single_eq_single_zero_one (h12 : j₁ ≠ j₂) (v : VarT fun _ : Fin N => m + 1) (h : v.1.1
    = j₁) (k : ℕ) :
    symmEqGtOneVariableVariable m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(0, v.1.2), v.2⟩ k := by
  ext w
  rw [symmEq_eq_oneVariable]
  by_cases hw : w = ⟨(0, v.1.2), v.2⟩
  · subst hw
    rw [oneVariable_zero_one_eq v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have h6 : oneVariableDef m j₁ j₂ w ≠ v := fun e =>
      hw (injective_oneVariable h12 (e.trans (oneVariable_zero_one_eq v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm h6)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem symmEq_single_eq_single (h12 : j₁ ≠ j₂) (v : VarT fun _ : Fin N => m + 1) (h : v.1.1
    = j₂) (k : ℕ) :
    symmEqGtOneVariableVariable m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(1, v.1.2), v.2⟩ k := by
  ext w
  rw [symmEq_eq_oneVariable]
  by_cases hw : w = ⟨(1, v.1.2), v.2⟩
  · subst hw
    rw [oneVariable_one_eq v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have h6 : oneVariableDef m j₁ j₂ w ≠ v := fun e =>
      hw (injective_oneVariable h12 (e.trans (oneVariable_one_eq v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm h6)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem symmEq_single_eq_zero (v : VarT fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    symmEqGtOneVariableVariable m j₁ j₂ (Finsupp.single v k) = 0 := by
  ext w
  have h6 : oneVariableDef m j₁ j₂ w ≠ v := fun e => h (by rw [← e]; exact oneVariable_one_eq_or w)
  simp [symmEq_eq_oneVariable, Finsupp.single_apply, h6, Ne.symm h6]

private theorem filterEq_single_eq_zero (v : VarT fun _ : Fin N => m + 1) (h : v.1.1 = j₁ ∨ v.1.1 =
    j₂) (k : ℕ) :
    filterEqGtNotOne m j₁ j₂ (Finsupp.single v k) = 0 := by
  unfold filterEqGtNotOne
  exact Finsupp.filter_single_of_neg _ (not_not.mpr h)

private theorem filterEq_single_eq_single (v : VarT fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    filterEqGtNotOne m j₁ j₂ (Finsupp.single v k) = Finsupp.single v k := by
  unfold filterEqGtNotOne
  exact Finsupp.filter_single_of_pos _ h

private theorem eq169 (h12 : j₁ ≠ j₂) {α β : Mon fun _ : Fin N => m +
    1}
    (hi : symmEqGtOneVariableVariable m j₁ j₂ α = symmEqGtOneVariableVariable m j₁ j₂ β) (ho : filterEqGtNotOne m j₁ j₂ α = filterEqGtNotOne m j₁ j₂
        β) :
    α = β := by
  ext v
  by_cases h1 : v.1.1 = j₁
  · have e : α (oneVariableDef m j₁ j₂ ⟨(0, v.1.2), v.2⟩) = β (oneVariableDef m j₁ j₂ ⟨(0, v.1.2),
      v.2⟩) :=
      DFunLike.congr_fun hi ⟨(0, v.1.2), v.2⟩
    rwa [oneVariable_zero_one_eq v h1] at e
  · by_cases h2 : v.1.1 = j₂
    · have e : α (oneVariableDef m j₁ j₂ ⟨(1, v.1.2), v.2⟩) = β (oneVariableDef m j₁ j₂ ⟨(1, v.1.2),
        v.2⟩) :=
        DFunLike.congr_fun hi ⟨(1, v.1.2), v.2⟩
      rwa [oneVariable_one_eq v h2] at e
    · have e := DFunLike.congr_fun ho v
      simpa [filterEqGtNotOne, Finsupp.filter_apply, h1, h2] using e
end Split

private theorem monomial_zero_imp_one {σ R : Type*} [CommSemiring R] : (monomial (0 : σ →₀ ℕ)
    (1 : R)) = 1 := by
  rw [← C_apply, C_1]

private theorem monomial_add_one_eq {σ R : Type*} [CommSemiring R] (s s' : σ →₀ ℕ) :
    (monomial (s + s') (1 : R)) = monomial s 1 * monomial s' 1 := by
  rw [monomial_mul, mul_one]

section Sec90
variable {N m : ℕ} {j₁ j₂ : Fin N} {K : Type} [Field K]

private theorem aevalEq_eq_one_eq (v : VarT fun _ : Fin N => m + 1) :
    aevalEqGtOneEq m j₁ j₂ K (X v) = if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩)
      else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v := by
  simp only [aevalEqGtOneEq, aeval_X]

private theorem aevalEq_monomial_single_one (h12 : j₁ ≠ j₂) (v : VarT fun _ : Fin N => m + 1) (k : ℕ) :
    aevalEqGtOneEq m j₁ j₂ K (monomial (Finsupp.single v k) 1) =
      C (monomial (symmEqGtOneVariableVariable m j₁ j₂ (Finsupp.single v k)) 1) *
        monomial (filterEqGtNotOne m j₁ j₂ (Finsupp.single v k)) 1 := by
  rw [← X_pow_eq_monomial, map_pow, aevalEq_eq_one_eq]
  by_cases h1 : v.1.1 = j₁
  · rw [if_pos h1, symmEq_single_eq_single_zero_one h12 v h1, filterEq_single_eq_zero v (Or.inl h1),
      monomial_zero_imp_one, mul_one, ← map_pow]
    exact congrArg C X_pow_eq_monomial
  · rw [if_neg h1]
    by_cases h2 : v.1.1 = j₂
    · rw [if_pos h2, symmEq_single_eq_single h12 v h2, filterEq_single_eq_zero v (Or.inr h2),
        monomial_zero_imp_one, mul_one, ← map_pow]
      exact congrArg C X_pow_eq_monomial
    · rw [if_neg h2, symmEq_single_eq_zero v (not_or.mpr ⟨h1, h2⟩), filterEq_single_eq_single v
        (not_or.mpr ⟨h1, h2⟩),
        monomial_zero_imp_one, map_one, one_mul, X_pow_eq_monomial]

private theorem aevalEq_monomial_one_eq_monomial_symmEq_one (h12 : j₁ ≠ j₂) (α : Mon fun _ : Fin N => m + 1) :
    aevalEqGtOneEq m j₁ j₂ K (monomial α 1) =
      C (monomial (symmEqGtOneVariableVariable m j₁ j₂ α) 1) * monomial (filterEqGtNotOne m j₁ j₂ α) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp only [symmEq_zero_mon_fin, filterEq_zero_mon_fin, monomial_zero_imp_one, map_one, mul_one]
  | add α β hα hβ =>
    simp only [symmEq_add_eq_symmEq, filterEq_add_eq_filterEq, monomial_add_one_eq, map_mul, hα, hβ]
    ring
  | single v k => exact aevalEq_monomial_single_one h12 v k

private theorem aevalEq_monomial_eq_monomial_symmEq_mul (h12 : j₁ ≠ j₂) (α : Mon fun _ : Fin N => m + 1) (c : K) :
    aevalEqGtOneEq m j₁ j₂ K (monomial α c) =
      C (monomial (symmEqGtOneVariableVariable m j₁ j₂ α) c) * monomial (filterEqGtNotOne m j₁ j₂ α) 1 := by
  have e : (monomial α c : Alg K fun _ : Fin N => m + 1) = C c * monomial α 1 := by
    rw [C_mul_monomial, mul_one]
  have hC : aevalEqGtOneEq m j₁ j₂ K (C c) = C (C c) := by
    simp only [aevalEqGtOneEq, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [e, map_mul, hC, aevalEq_monomial_one_eq_monomial_symmEq_one h12, ← mul_assoc, ← C_mul]
  congr 2
  rw [C_mul_monomial, mul_one]

private theorem coeffTwo_eq_sum_mem (h12 : j₁ ≠ j₂) (b : Mon fun _ : Fin N => m + 1) (P : Alg K fun _ :
    Fin N => m + 1) :
    coeffTwoDef m j₁ j₂ K b P = ∑ α ∈ P.support,
      if filterEqGtNotOne m j₁ j₂ α = b then monomial (symmEqGtOneVariableVariable m j₁ j₂ α) (P.coeff α) else 0 := by
  unfold coeffTwoDef
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [aevalEq_monomial_eq_monomial_symmEq_mul h12, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp_all
end Sec90

section Weights
variable {N m : ℕ} {j₁ j₂ : Fin N} {p : ℕ}

private theorem wdeg_one_fin_imp_single_eq_mul (w : VarT fun _ : Fin 2 => m + 1) (k : ℕ) :
    wdeg p (1 : Fin 2 → ℝ) (Finsupp.single w k) = k * ((p : ℝ) ^ (w.1.2 + 1) / (p : ℝ) ^ (m +
            1)) := by
  simp [wdeg, varWt, Finsupp.weight_single]

private theorem wdeg_one_fin_imp_eq_wdeg_one (h12 : j₁ ≠ j₂) (α : Mon fun _ : Fin N => m + 1) :
    wdeg p (1 : Fin N → ℝ) α = wdeg p (1 : Fin 2 → ℝ) (symmEqGtOneVariableVariable m j₁ j₂ α) +
      (weightOneEqVariable m j₁ j₂ p α : ℝ) * p / (p : ℝ) ^ (m + 1) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [wdeg, weightOneEqVariable, symmEq_zero_mon_fin]
  | add α β hα hβ =>
    simp only [wdeg, weightOneEqVariable, symmEq_add_eq_symmEq, map_add, Nat.cast_add] at hα hβ ⊢
    rw [hα, hβ]
    ring
  | single v k =>
    by_cases h1 : v.1.1 = j₁
    · have hi : wdeg p (1 : Fin 2 → ℝ) (symmEqGtOneVariableVariable m j₁ j₂ (Finsupp.single v k)) =
          k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
        rw [symmEq_single_eq_single_zero_one h12 v h1]
        exact wdeg_one_fin_imp_single_eq_mul _ k
      rw [hi]
      simp [wdeg, weightOneEqVariable, oneEqOr, varWt, Finsupp.weight_single, h1] <;> ring
    · by_cases h2 : v.1.1 = j₂
      · have hi : wdeg p (1 : Fin 2 → ℝ) (symmEqGtOneVariableVariable m j₁ j₂ (Finsupp.single v k)) =
            k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
          rw [symmEq_single_eq_single h12 v h2]
          exact wdeg_one_fin_imp_single_eq_mul _ k
        rw [hi]
        simp [wdeg, weightOneEqVariable, oneEqOr, varWt, Finsupp.weight_single, h2] <;> ring
      · rw [symmEq_single_eq_zero v (not_or.mpr ⟨h1, h2⟩)]
        simp [wdeg, weightOneEqVariable, oneEqOr, varWt, Finsupp.weight_single, h1, h2] <;> ring

private theorem weightOne_filterEq_eq_weightOne (α : Mon fun _ : Fin N => m + 1) :
    weightOneEqVariable m j₁ j₂ p (filterEqGtNotOne m j₁ j₂ α) = weightOneEqVariable m j₁ j₂ p α := by
  induction α using Finsupp.induction_linear with
  | zero => rw [filterEq_zero_mon_fin]
  | add α β hα hβ =>
    simp only [weightOneEqVariable, filterEq_add_eq_filterEq, map_add] at hα hβ ⊢
    rw [hα, hβ]
  | single v k =>
    by_cases h : v.1.1 = j₁ ∨ v.1.1 = j₂
    · rw [filterEq_single_eq_zero v h]
      simp [weightOneEqVariable, oneEqOr, Finsupp.weight_single, h]
    · rw [filterEq_single_eq_single v h]
end Weights

theorem factPrime31 : FactPrimeFieldFinNe := by
  intro p _ K _ N m j₁ j₂ h12 P
  refine ⟨fun b γ _ hP => ?_, fun hP0 => ?_⟩
  · rw [coeffTwo_eq_sum_mem h12]
    refine sum_mem fun α hα => ?_
    split_ifs with hb
    · unfold wtEq
      rw [monomial_mem_restrictSupport]
      left
      have h8 : wdeg p (1 : Fin N → ℝ) α = γ := by
        unfold wtEq at hP
        rw [mem_restrictSupport_iff] at hP
        exact hP hα
      rw [wdeg_one_fin_imp_eq_wdeg_one h12 α, ← weightOne_filterEq_eq_weightOne, hb] at h8
      show wdeg p (1 : Fin 2 → ℝ) (symmEqGtOneVariableVariable m j₁ j₂ α) = _
      linarith
    · exact zero_mem _
  · obtain ⟨d, hd⟩ := ne_zero_iff.mp hP0
    obtain ⟨α₀, hα₀, h9⟩ := P.support.exists_min_image (weightOneEqVariable m j₁ j₂ p) ⟨d,
        mem_support_iff.mpr hd⟩
    refine ⟨filterEqGtNotOne m j₁ j₂ α₀, fun v fn94 => ?_, fun a ha => ?_, fun h0 => ?_⟩
    · unfold filterEqGtNotOne at fn94
      rw [Finsupp.support_filter, Finset.mem_filter] at fn94
      exact not_or.mp fn94.2
    · rw [weightOne_filterEq_eq_weightOne]
      exact h9 a ha
    · have e := congrArg (fun q : Alg K fun _ : Fin 2 => m + 1 => q.coeff (symmEqGtOneVariableVariable m j₁ j₂ α₀)) h0
      rw [coeffTwo_eq_sum_mem h12, coeff_sum, Finset.sum_eq_single α₀, if_pos rfl, coeff_monomial,
          if_pos rfl] at e
      · exact mem_support_iff.mp hα₀ e
      · intro α _ h6
        split_ifs with hb
        · rw [coeff_monomial, if_neg]
          intro hi
          exact h6 (eq169 h12 hi hb)
        · rfl
      · intro h
        exact absurd hα₀ h

end ExplicitBounds2.SubspaceTheorem2
