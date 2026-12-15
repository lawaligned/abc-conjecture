import Arithmetic.ExplicitBounds.NSZeroLeOne.Defs
import Arithmetic.ExplicitBounds.NSZeroLeOne.ZeroLeLogNormAnd
import Arithmetic.ExplicitBounds.NSZeroLeOne.NeZeroAndInfinitePlaceLeExpOneAdd
import Arithmetic.ExplicitBounds.NSZeroLeOne.IdealProdPowDvd
import Arithmetic.NSFactPrimeField.FinPowAddOneNamespace

section

noncomputable section

namespace ExplicitBounds2.NSZeroLeOne

open _root_.NumberField Module
open CoreLib.JetTheory.NSCoprime (ex)

section Helpers

variable {F : Type} [Field F] [NumberField F]

private theorem zero_le_oneAdd : 0 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold Arithmetic2.NSFactPrimeField.oneAddLog4
  linarith [Real.log_nonneg h]

private theorem sum_le2 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  have h : ∑ j, ex r j = r + ∑ i ∈ Finset.range (r ^ 2 + 1), i := by
    have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
      simp [ex, Fin.succ_ne_zero]
    rw [Fin.sum_univ_succ, Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => h1 i,
      Fin.sum_univ_eq_sum_range (fun i => i + 1)]
    simp [ex]
  have hsum := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  rw [Nat.add_sub_cancel] at hsum
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  rw [h]
  nlinarith

private theorem ne_zero_and_span (U : Ideal (𝓞 F)) (hU : U ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = U * m ∧
      Arithmetic2.NSFactPrimeField.logMaxOne u ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F ∧
      logNorm u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) ∧
      0 < Ideal.absNorm m ∧ Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
          by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN : (0 : ℝ) < Ideal.absNorm U :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))
  obtain ⟨t, h6⟩ : ∃ t : ℝ, t = (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / finrank ℚ F) := ⟨_, rfl⟩
  have ht : t = Real.exp (Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F) := by
    rw [h6, Real.rpow_def_of_pos hN, mul_one_div]
  have htd : t ^ finrank ℚ F = Ideal.absNorm U := by
    rw [h6, ← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne',
      Real.rpow_one]
  obtain ⟨u, x2, hu0, hw⟩ := ne_zero_and_infinitePlace_le_exp_oneAdd U hU (fun _ => t)
    (fun _ => h6 ▸ Real.rpow_pos_of_pos hN _)
    (by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd])
  have hlh : Arithmetic2.NSFactPrimeField.logMaxOne u ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
    refine logMax_le6 u
      (add_nonneg zero_le_oneAdd (div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 ?_)) hd.le))
      fun w => (hw w).trans_eq (by rw [ht, Real.exp_add])
    exact_mod_cast hN
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 x2)
  have hm0 : 0 < Ideal.absNorm m := by
    refine Nat.pos_of_ne_zero fun h => hu0 ?_
    rw [← Ideal.span_singleton_eq_bot, hm, Ideal.absNorm_eq_zero_iff.1 h, Ideal.mul_bot]
  have hsplit : logNorm u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) := by
    rw [logNorm_eq_log_absNorm, hm, map_mul, Nat.cast_mul,
      Real.log_mul hN.ne' (Nat.cast_pos.2 hm0).ne']
  refine ⟨u, m, hu0, hm, hlh, hsplit, hm0, ?_⟩
  have h1 := (zero_le_logNorm_and u hu0).2
  have h2 : (finrank ℚ F : ℝ) * Arithmetic2.NSFactPrimeField.logMaxOne u ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F + Real.log
      (Ideal.absNorm U : ℝ) := by
    calc (finrank ℚ F : ℝ) * Arithmetic2.NSFactPrimeField.logMaxOne u
        ≤ finrank ℚ F * (Arithmetic2.NSFactPrimeField.oneAddLog4 F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F) :=
          mul_le_mul_of_nonneg_left hlh hd.le
      _ = _ := by rw [mul_add, mul_div_cancel₀ _ hd.ne']
  have h3 := h1.trans h2
  rw [hsplit, add_comm (_ * Arithmetic2.NSFactPrimeField.oneAddLog4 F)] at h3
  exact (add_le_add_iff_left _).1 h3

end Helpers

theorem aux238 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (y : 𝓞 F)
    (hy : y ≠ 0) :
    ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
      Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧
      (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
        Arithmetic2.NSFactPrimeField.logMaxOne (∏ j, u j ^ k j) ≤ Arithmetic2.NSFactPrimeField.logMaxOne y + (r : ℝ) ^ 4 * Arithmetic2.NSFactPrimeField.oneAddLog4 F) ∧
      (1 - 2 / (r : ℝ)) * logNorm y - fn36 (Ideal.span {y}) ≤
        logNorm (∏ j, u j ^ (ex r j - 1)) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := ideal_prod_pow_dvd r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (CoreLib.JetTheory.NSCoprime.one_le_and_le_pow (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := fun j hj => hyb <| by
    rw [← Ideal.zero_eq_bot, ← zero_dvd_iff]
    refine dvd_trans ?_ hdvd
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, ← Ideal.zero_eq_bot,
      zero_pow (by have := hex j; omega)])]
  have h6 : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  choose u m hu0 hum hlh x2 hm0 x3 using fun j => ne_zero_and_span (U j) (hU j)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ j, (Ideal.absNorm (m j) : ℤ) ^ ex r j := ⟨_, rfl⟩
  have h8 : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * ∏ j, m j ^ ex r j := by
    rw [← Ideal.prod_span_singleton]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow, Finset.prod_mul_distrib]
  have hmem : (n : 𝓞 F) * y ∈ Ideal.span {∏ j, u j ^ ex r j} := by
    rw [h8, mul_comm (n : 𝓞 F) y]
    refine Ideal.mul_mem_mul ((Ideal.dvd_iff_le.1 hdvd) (Ideal.mem_span_singleton_self y)) ?_
    rw [hn]
    push_cast
    exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
  obtain ⟨y₂, hy₂⟩ := Ideal.mem_span_singleton'.1 hmem
  have x4 : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ logNorm y := by
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))
        (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) =
        ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      simp [map_prod, map_pow]
    rw [logNorm_eq_log_absNorm]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod fun j _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (h6 j).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log (Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (h6 j)) _)
          (hc ▸ Nat.cast_le.2 hle)
  refine ⟨u, n, y₂, ?_, ?_, (by rw [← hy₂, mul_comm]), fun k hk => ?_, ?_⟩
  · rw [hn]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne')
  · have h9 : Real.log |(n : ℝ)| = ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [hn]
      push_cast
      rw [abs_of_nonneg (by positivity),
        Real.log_prod fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne')]
      simp only [Real.log_pow]
    rw [h9]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (x3 j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F) :=
          by rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * (finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le2 hr)
            (mul_nonneg hd.le zero_le_oneAdd)
      _ = _ := by rw [Nat.cast_pow]; ring
  · have hyh := (zero_le_logNorm_and y hy).2
    have hj : ∀ j, (k j : ℝ) * Arithmetic2.NSFactPrimeField.logMaxOne (u j) ≤
        (ex r j : ℝ) * (Arithmetic2.NSFactPrimeField.oneAddLog4 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            fun j =>
      mul_le_mul (by exact_mod_cast hk j) (hlh j)
        (by unfold Arithmetic2.NSFactPrimeField.logMaxOne; exact Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)
    calc Arithmetic2.NSFactPrimeField.logMaxOne (∏ j, u j ^ k j) ≤ ∑ j, (k j : ℝ) * Arithmetic2.NSFactPrimeField.logMaxOne (u j) := logMax_prod_mem_pow _ u k
      _ ≤ ∑ j, (ex r j : ℝ) * (Arithmetic2.NSFactPrimeField.oneAddLog4 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ
          F) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = ((∑ j, ex r j : ℕ) : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F +
            (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F := by
          rw [Nat.cast_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F + logNorm y / finrank ℚ F :=
          add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le2 hr) zero_le_oneAdd)
            (div_le_div_of_nonneg_right x4 hd.le)
      _ ≤ (r : ℝ) ^ 4 * Arithmetic2.NSFactPrimeField.oneAddLog4 F + Arithmetic2.NSFactPrimeField.logMaxOne y := by
          rw [Nat.cast_pow]
          gcongr
          rw [div_le_iff₀ hd]
          exact hyh.trans_eq (mul_comm _ _)
      _ = Arithmetic2.NSFactPrimeField.logMaxOne y + (r : ℝ) ^ 4 * Arithmetic2.NSFactPrimeField.oneAddLog4 F := add_comm _ _
  · rw [logNorm_prod_pow_eq u (fun j => ex r j - 1) hu0, logNorm_eq_log_absNorm y]
    refine hineq.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Nat.cast_sub (hex j), Nat.cast_one, x2 j]
    have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm1)
      (sub_nonneg.2 (Nat.one_le_cast.2 (hex j)))

end ExplicitBounds2.NSZeroLeOne
