import Arithmetic.ExplicitBounds.NSZeroLeOne.Defs
import Arithmetic.ExplicitBounds.NSZeroLeOne.FinrankMulDivAdd
import Arithmetic.ExplicitBounds.NSZeroLeOne.ZeroLeLogNormAnd
import Arithmetic.ExplicitBounds.NSZeroLeOne.NeZeroAndInfinitePlaceLeExpOneAdd
import Arithmetic.NSFactPrimeField.FinPowAddOneNamespace

section

noncomputable section

namespace ExplicitBounds2.NSZeroLeOne

open _root_.NumberField Module

private theorem zero_le_log_absNorm {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) : 0 ≤ Real.log (Ideal.absNorm I : ℝ) :=
  Real.log_nonneg <| by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 hI)

theorem ne_zero_and_eq_mul_and_logMax {F : Type} [Field F] [NumberField F] (X : F) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp B) :
    ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧ Arithmetic2.NSFactPrimeField.logMaxOne c ≤ AbcStatement2.ht X + Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧
      Arithmetic2.NSFactPrimeField.logMaxOne a ≤ AbcStatement2.ht X + Arithmetic2.NSFactPrimeField.oneAddLog4 F + B ∧ Arithmetic2.NSFactPrimeField.logMaxOne (c - a) ≤ AbcStatement2.ht X +
          Arithmetic2.NSFactPrimeField.oneAddLog4 F + B + 1 ∧
      finrank ℚ F * (AbcStatement2.ht X - B) ≤ logNorm c ∧
      Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h6 : 0 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    unfold Arithmetic2.NSFactPrimeField.oneAddLog4
    linarith
  obtain ⟨a', c', hc', h8⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hc'
  obtain ⟨J, tendstoAtTop⟩ :=
    Ideal.dvd_iff_le.2 (Ideal.span_mono (show ({c'} : Set (𝓞 F)) ⊆ {a', c'} by simp))
  have h9 : Ideal.span {a', c'} * J ≠ ⊥ := by rw [← tendstoAtTop]; simpa using hc0
  have hD : Ideal.span {a', c'} ≠ ⊥ := fun h ↦ h9 (by rw [h, Ideal.bot_mul])
  have h10 : J ≠ ⊥ := fun h ↦ h9 (by rw [h, Ideal.mul_bot])
  have h11 : (0 : ℝ) < Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h10)
  obtain ⟨L, hL⟩ : ∃ L, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have h14 : 0 ≤ L := hL ▸ zero_le_log_absNorm h10
  have h15 : (finrank ℚ F : ℝ) * (L / finrank ℚ F) = L := mul_div_cancel₀ _ hd.ne'
  have hs : 0 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F + L / finrank ℚ F := add_nonneg h6 (div_nonneg h14 hd.le)
  have hnorm : logNorm c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    rw [logNorm_eq_log_absNorm, tendstoAtTop, map_mul, Nat.cast_mul, Real.log_mul _ h11.ne', hL]
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 hD
  obtain ⟨S, hS⟩ : ∃ S, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ finrank ℚ F * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = finrank ℚ F * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h16 := finrank_mul_div_add F a' c' hc0
  rw [h8, hnorm, hS] at h16
  obtain ⟨c, x2, hc, h17⟩ := ne_zero_and_infinitePlace_le_exp_oneAdd J h10
    (fun _ ↦ Real.exp (L / finrank ℚ F)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, h15,
        ← hL, Real.exp_log h11]
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, (a : F) = X * c := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 <| tendstoAtTop ▸
      Ideal.mul_mem_mul (Ideal.subset_span (by simp) : a' ∈ Ideal.span {a', c'}) x2
    refine ⟨a, ?_⟩
    rw [← h8, div_mul_eq_mul_div,
      eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc')]
    exact_mod_cast ha
  have h18 : Arithmetic2.NSFactPrimeField.logMaxOne c ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F + L / finrank ℚ F :=
    logMax_le6 c hs fun w ↦ by
      rw [Real.exp_add]; exact h17 w
  have h19 : Arithmetic2.NSFactPrimeField.logMaxOne a ≤ B + (Arithmetic2.NSFactPrimeField.oneAddLog4 F + L / finrank ℚ F) :=
    logMax_le6 a (add_nonneg hB hs) fun w ↦ by
      rw [ha, map_mul, Real.exp_add, Real.exp_add]
      exact mul_le_mul (hX w) (h17 w) (by positivity) (by positivity)
  have hac : (a : F) / c = X := by rw [ha, mul_div_cancel_right₀ _ (by exact_mod_cast hc)]
  have h20 := finrank_mul_div_add F a c hc
  rw [hac, hS] at h20
  have x3 := zero_le_log_absNorm (I := Ideal.span {a, c}) fun h ↦
    hc (Ideal.span_eq_bot.1 h c (by simp))
  have x4 := (zero_le_logNorm_and c hc).2
  have hdc := mul_le_mul_of_nonneg_left h18 hd.le
  rw [mul_add, h15] at hdc
  have hsub := logMax_add_le_max_logMax_add_one c (-a)
  rw [logMax_sub_eq_logMax, ← sub_eq_add_neg] at hsub
  generalize L / finrank ℚ F = ℓ at *
  have h22 : ℓ ≤ AbcStatement2.ht X := le_of_mul_le_mul_left (by linarith) hd
  have hmax : max (Arithmetic2.NSFactPrimeField.logMaxOne c) (Arithmetic2.NSFactPrimeField.logMaxOne a) ≤ AbcStatement2.ht X + Arithmetic2.NSFactPrimeField.oneAddLog4 F + B := max_le
      (by linarith) (by linarith)
  exact ⟨a, c, hc, ha, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ExplicitBounds2.NSZeroLeOne
