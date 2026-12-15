import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEqFinrankEq
import Arithmetic.ExplicitBounds.NSAbsLeMul.CardAlgHomEqFinrank
import Arithmetic.ExplicitBounds.NSAbsLeMul.GenEqDim
import Arithmetic.ExplicitBounds.NSAbsLeMul.AdjoinEqTopAnd

section

noncomputable section

namespace ExplicitBounds2.NSOneLeOne

open NumberField ExplicitBounds2.NSAbsLeMul2 Polynomial

variable {F : Type} [Field F] [NumberField F]

private theorem one_le_oneAdd : 1 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold Arithmetic2.NSFactPrimeField.oneAddLog4
  linarith [Real.log_nonneg h]

private theorem aux227 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  rw [← NSAbsLeMul2.norm_eq_abs_norm, ← NSAbsLeMul2.card_algHom_eq_finrank,
    ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

private theorem aux122 {d : ℕ} (hd : Module.finrank ℚ F = d) (θ : F) (f : ℤ[X])
    (h8 : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ max 1 (house θ) ^ d * 2 ^ d := by
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  have e : ‖algebraMap ℤ ℚ (f.coeff i)‖ = |(f.coeff i : ℝ)| := by simp [Int.norm_eq_abs]
  rw [h8, coeff_map, e, hd, max_comm] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow d (d / 2))
    (by positivity))

private theorem aeval_derivative_le_mul (θ : F) (f : ℤ[X]) {d : ℕ} (h6 : f.natDegree = d)
    (hd : 0 < d) {M H : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (hH : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * (d * M * H ^ (d - 1)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aeval_eq_sum_range' hlt]
  refine (house_sum_le_sum_house _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_).trans
    (by rw [Finset.card_range, nsmul_eq_mul])
  rw [Finset.mem_range] at hi
  rw [zsmul_eq_mul]
  refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hM))
  · rw [house_intCast, coeff_derivative]
    push_cast
    rw [abs_mul, mul_comm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i + 1)]
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt hi) (hc _) (abs_nonneg _) (by positivity)
  · rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) hθ _).trans (pow_le_pow_right₀ hH (by omega))

private theorem logPlus_le_mul_add {d : ℕ} (hd : 0 < d) {N : ℤ} {H L : ℝ} (hH : 1 ≤ H)
    (hL : 1 ≤ L) (h8 : Real.log H ≤ 2 * (d + 1) * L)
    (hN : |(N : ℝ)| ≤ (d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :
    Arithmetic2.logPlus N ≤ 4 * (d + 1) ^ 3 * L := by
  have h9 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : (1 : ℝ) ≤ d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1)) :=
    one_le_mul_of_one_le_of_one_le h9 (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h9 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH)
        (one_le_pow₀ one_le_two))) (one_le_pow₀ hH))
  have h10 : Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) =
      d * (2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Nat.cast_sub hd, Nat.cast_one]
    ring
  have h11 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h14 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h15 : 2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H ≤
      (4 * (d : ℝ) ^ 2 + 5 * d - 2) * L := by
    nlinarith [mul_le_mul_of_nonneg_left h8 (by linarith : (0 : ℝ) ≤ 2 * d - 1),
      mul_le_mul_of_nonneg_left h14 (by positivity : (0 : ℝ) ≤ d)]
  calc Arithmetic2.logPlus N ≤ Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :=
        Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB) hN)
    _ ≤ d * ((4 * (d : ℝ) ^ 2 + 5 * d - 2) * L) := by
        rw [h10]
        exact mul_le_mul_of_nonneg_left h15 (by positivity)
    _ ≤ 4 * (d + 1) ^ 3 * L := by nlinarith

theorem mul27 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (hd : Module.finrank ℚ F = d) (h8 : f.Monic) (h6 : f.natDegree = d)
    (h9 : Polynomial.aeval θ f = 0) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * Arithmetic2.NSFactPrimeField.oneAddLog4 F) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧
      (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      Arithmetic2.logPlus Δ ≤ 4 * (d + 1) ^ 3 * Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧
      ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have h10 : 0 < d := hd ▸ Module.finrank_pos
  have h11 := NSAbsLeMul2.linearIndependent_fin_eq_gt d θ hind
  have h14 : aeval (θ : F) f = 0 := by rw [← NSAbsLeMul2.aeval_eq_aeval, h9]; rfl
  obtain ⟨N, hN, A, B, hAB⟩ :=
    NSAbsLeMul2.eq_norm_aeval_derivative d (θ : F) h11 hd h10 f h8 h6 h14
  have h15 : (((-1) ^ (d * (d - 1) / 2) * N : ℤ) : ℚ) =
      Algebra.discr ℚ (NSAbsLeMul2.genEqDim d (θ : F) h11 hd h10).basis := by
    rw [NSAbsLeMul2.discr_genEq_basis_eq d (θ : F) h11 hd h10 f h8 h6 h14, ← hN]
    push_cast
    rfl
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A,
    C ((-1) ^ (d * (d - 1) / 2)) * B, by rw [C_mul, ← hAB]; ring⟩, ?_,
    NSAbsLeMul2.mul_eq_sum_fin d θ h11 hd h10 f h8 h6 h9 _ h15⟩
  · have := Algebra.discr_not_zero_of_basis ℚ
      (NSAbsLeMul2.genEqDim d (θ : F) h11 hd h10).basis
    rw [← h15] at this
    exact_mod_cast this
  · have hH := le_max_left 1 (house (θ : F))
    have x2 := aeval_derivative_le_mul (θ : F) f h6 h10
      (aux122 hd _ f (NSAbsLeMul2.minpoly_eq_map_algebraMap d (θ : F) h11 f h8 h6 h14)) hH
      (le_max_right _ _)
    have hnorm : ((Algebra.norm ℤ (aeval θ (derivative f)) : ℤ) : ℚ) = N := by
      rw [Algebra.coe_norm_int, NSAbsLeMul2.aeval_eq_aeval, hN]
    have hN' := aux227 (aeval θ (derivative f))
    rw [Int.cast_injective hnorm, NSAbsLeMul2.aeval_eq_aeval, hd] at hN'
    replace hN' := hN'.trans (pow_le_pow_left₀ (house_nonneg _) x2 _)
    have h16 : Arithmetic2.logPlus ((-1) ^ (d * (d - 1) / 2) * N) = Arithmetic2.logPlus N := by
      simp only [Arithmetic2.logPlus, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
    rw [h16]
    exact logPlus_le_mul_add h10 hH one_le_oneAdd hθ hN'

end ExplicitBounds2.NSOneLeOne
