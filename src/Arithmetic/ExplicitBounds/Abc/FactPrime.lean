import Arithmetic.ExplicitBounds.Abc.Basic

open MvPolynomial
open CoreLib.JetTheory.Jet

namespace ExplicitBounds2.Abc.AbcReduction
open Arithmetic2

private theorem wdeg_eq_zero_mul (p : ℕ) [Fact p.Prime] (n : ℕ) (ω : Fin 2 → ℝ) (x : Mon (constDep 2 n)) :
    wdeg p ω x = ω 0 * wdeg p (indWt {0}) x + ω 1 * wdeg p (indWt {1}) x := by
  simp [wdeg_eq_sum_pdeg_div, Fin.sum_univ_two, indWt]

private theorem mul_add_mul_le {t₀ t₁ x₀ x₁ D N : ℝ} (ht₀ : 0 ≤ t₀) (h6 : t₀ ≤ 1 / 4) (ht₁ : 0 ≤ t₁)
    (h8 : t₁ ≤ 1 / 4) (hx₀ : x₀ ≤ N - D) (hx₁ : x₁ ≤ N - D) (hx : x₀ + x₁ ≤ N) (hDN : 2 * D ≤ N) :
    t₀ * x₀ + t₁ * x₁ ≤ (t₀ + t₁) * D + (N - 2 * D) / 4 := by
  rcases le_total x₀ D with h₀ | h₀ <;> rcases le_total x₁ D with h₁ | h₁
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg ht₁ (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 h8) (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h₀)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 h8)
      (sub_nonneg.2 h₁)]

private theorem mul_mul_add {e m D : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (hG : 4 * (m + 1) ^ 2 * (e + 1) ≤ e * D) :
    ((e * D - 4 * (m + 1) ^ 2 * (e + 1) : ℕ) : ℝ) + (e + m + 2) ≤
      (((e + 1 : ℕ) : ℝ) - 1) * D - (((e + 1 : ℕ) : ℝ) + m + 1) * (4 * m + 3) := by
  rw [Nat.cast_sub hG]
  push_cast
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h6 : (1 : ℝ) ≤ e := by exact_mod_cast he
  nlinarith [mul_le_mul hm' h6 zero_le_one (by linarith)]

theorem factPrime61 : FactPrimeImpFactPrime12 := by
  intro x2 x3 p _ K _ r m D N κ k τ hm hDN hk hτ P hP
  simp only [auxSpace, Submodule.mem_inf, Submodule.mem_iInf] at hP
  obtain ⟨⟨hPN, hPi⟩, x4⟩ := hP
  have hk' : (r + 2) ^ 3 * (N + 1) ≤ k := le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) hk)
  have h6 : (N : ℝ) ≤ k := by
    have : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left (N + 1) (by positivity))) hk'
    exact_mod_cast this
  have h8 : toAbcJets p K r m P ∈ wtLE p _ K 1 k :=
    mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 ((x2 p K r m).1 1 N P hPN) a ha).trans h6
  have h9 : toAbcJets p K r m P ∈ wtLE p _ K τ (thresholds D N κ τ 0) := by
    refine (x2 p K r m).1 τ _ P (mem_wtLE_dep_iff.2 fun a ha => ?_)
    have h1 := mem_wtLE_dep_iff.1 hPN a ha
    have h0 := mem_wtLE_dep_iff.1 (hPi 0) a ha
    have x5 := mem_wtLE_dep_iff.1 (hPi 1) a ha
    rw [wdeg_eq_zero_mul] at h1 ⊢
    rw [thresholds]
    exact mul_add_mul_le (hτ _).1 (hτ _).2 (hτ _).1 (hτ _).2 (by simpa using h0) (by simpa using x5)
      (by simpa using h1) (by exact_mod_cast hDN)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h8, h9⟩, ?_⟩)
  refine Submodule.mem_iInf _ |>.2 fun f => ?_
  beta_reduce
  simp only [null, sup_bot_eq]
  by_cases h0 : exponents r m D κ 0 f = 0
  · rw [h0, pow_zero, ← one_mul (toAbcJets p K r m P)]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) h8
  obtain ⟨v, e⟩ | i := f
  swap
  · exact absurd rfl h0
  have hG : 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ (e : ℕ) * D := by
    simp only [exponents] at h0; omega
  have he : 1 ≤ (e : ℕ) := by
    rcases Nat.eq_zero_or_pos (e : ℕ) with h | h
    · rw [h] at hG; simp at hG
    · exact h
  have fn94 := x4 v ((e : ℕ) + 1) (by omega) (by omega)
  have x6 := x3 p K r m N (exponents r m D κ 0 (.inl (v, e))) k v e _ P
    hk' hPN fn94
    (by simpa [exponents] using mul_mul_add hm he hG)
  simpa [fam] using x6

end ExplicitBounds2.Abc.AbcReduction
