import Arithmetic.ExplicitBounds.Abc.Basic

open MvPolynomial

namespace ExplicitBounds2.Abc.AbcReduction
open Arithmetic2

private lemma logPlus_le3 {x : ℤ} (hx : |x| ≤ 3) : Arithmetic2.logPlus x ≤ 2 := by
  have h1 : (0 : ℝ) < max 1 |(x : ℝ)| := lt_max_of_lt_left one_pos
  have h2 : max 1 |(x : ℝ)| ≤ 3 := by
    refine max_le (by norm_num) ?_
    have h : ((|x| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hx
    simpa [Int.cast_abs] using h
  have h3 := Real.log_le_sub_one_of_pos h1
  unfold Arithmetic2.logPlus
  linarith

private lemma smallPoly {ι : Type} {k Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : 2 * (Q : ℝ) ≤ J)
    (hd : F.totalDegree ≤ k) (hc : ∀ a, |F.coeff a| ≤ 3) : SmallPoly k Q J F := by
  refine ⟨hd, fun a => ?_⟩
  have h := mul_le_mul_of_nonneg_left (logPlus_le3 (hc a)) (Nat.cast_nonneg (α := ℝ) Q)
  linarith

private lemma abs_mvPolynomial_coeff_abs {ι : Type} (i : ι) (a : ι →₀ ℕ)
    : |(X i : MvPolynomial ι ℤ).coeff a| ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

private lemma abs_linForm_coeff_abs (r : ℕ) (v : Fin 3)
    (a : AbcVars r →₀ ℕ) : |(linForm r v).coeff a| ≤ 2 := by
  fin_cases v
  · exact (abs_mvPolynomial_coeff_abs _ a).trans (by norm_num)
  · exact (abs_mvPolynomial_coeff_abs _ a).trans (by norm_num)
  · show |(X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (AbcVars r) ℤ).coeff a| ≤ 2
    rw [show (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (AbcVars r) ℤ).coeff a =
      (X (Sum.inl 0) : MvPolynomial (AbcVars r) ℤ).coeff a +
          (X (Sum.inl 1) : MvPolynomial (AbcVars r) ℤ).coeff a by
        simp]
    exact (abs_add_le _ _).trans (by linarith [abs_mvPolynomial_coeff_abs (Sum.inl 0 : AbcVars r) a,
                                       abs_mvPolynomial_coeff_abs (Sum.inl 1 : AbcVars r) a])

private lemma linForm_totalDegree_le_one2 (r : ℕ) (v : Fin 3) : (linForm r v).totalDegree ≤ 1 := by
  fin_cases v
  · simp [linForm, totalDegree_X]
  · simp [linForm, totalDegree_X]
  · simp only [linForm, Fin.reduceFinMk, Matrix.cons_val]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])

private lemma inr_inl_mul_prod (r : ℕ) (v : Fin 3) : ∃ s, (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (AbcVars r) ℤ) =
        monomial s 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (AbcVars r) ℤ) =
      monomial s 1 := by
    refine Finset.prod_induction _ (fun F => ∃ s, F = monomial s 1) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by simp⟩
    · intro e _
      exact ⟨_, X_pow_eq_monomial⟩
  exact ⟨Finsupp.single _ 1 + s, by rw [hs, X, monomial_mul_monomial, one_mul]⟩

private lemma inr_inl_mul_prod_fin_inr_pow (r : ℕ) (v : Fin 3) : (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (AbcVars r) ℤ).totalDegree ≤
        r ^ 2 + 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have h : (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (AbcVars r) ℤ).totalDegree ≤
      r * r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X_pow]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun e : Fin r => (e : ℕ) + 1) r
      (fun e _ => e.isLt)
  nlinarith

theorem smallPolys : SmallPolys := by
  intro r k Q J hk hQ
  have hQ' : 2 * (Q : ℝ) ≤ J := hQ
  have h6 : 1 ≤ k := le_of_add_le_right hk
  refine ⟨fun v => smallPoly hQ' ?_ fun a => ?_, fun j f => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ((linForm_totalDegree_le_one2 r v).trans h6) ?_)
    exact (inr_inl_mul_prod_fin_inr_pow r v).trans hk
  · obtain ⟨s, hs⟩ := inr_inl_mul_prod r v
    classical
    rw [factorRel, coeff_sub, hs, coeff_monomial]
    refine (abs_sub _ _).trans ?_
    have := abs_linForm_coeff_abs r v a
    split_ifs <;> simp <;> linarith
  · rcases j with _ | j <;> rcases f with x | i
    · exact smallPoly hQ' (by simpa [fam, totalDegree_X] using h6)
        fun a => (abs_mvPolynomial_coeff_abs _ a).trans (by norm_num)
    · exact smallPoly hQ' (by simp [fam]) fun a => by
        classical
        simp only [fam, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact smallPoly hQ' (by simp [fam]) fun a => by
        classical
        simp only [fam, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact smallPoly hQ' ((linForm_totalDegree_le_one2 r _).trans h6)
        fun a => (abs_linForm_coeff_abs r _ a).trans (by norm_num)

end ExplicitBounds2.Abc.AbcReduction
