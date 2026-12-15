import Arithmetic.ExplicitBounds.NSZeroLeOne.AbsInlEqGtRescaleBy
import Arithmetic.ExplicitBounds.NSZeroLeOne.ZeroLeLogNormAnd
import Arithmetic.ExplicitBounds.LogPlusMulLeLogPlus

section

noncomputable section

namespace ExplicitBounds2.NSZeroLeOne

open _root_.NumberField Module
open CoreLib.JetTheory.NSCoprime (ex)

private theorem logPlus_le2 {n : ℤ} (hn : n ≠ 0) {B : ℝ} (h : Real.log |(n : ℝ)| ≤ B) :
    Arithmetic2.logPlus n ≤ B :=
  (logPlus_eq_log_abs n hn).trans_le h

private theorem logPlus_mul_le_logPlus_add_logPlus_add (a b c e f : ℤ) :
    Arithmetic2.logPlus (a * b * c * e * f) ≤ Arithmetic2.logPlus a + Arithmetic2.logPlus b + Arithmetic2.logPlus c + Arithmetic2.logPlus e + Arithmetic2.logPlus f := by
  linarith [logPlus_mul_le_logPlus2 (a * b * c * e) f, logPlus_mul_le_logPlus2 (a * b * c) e, logPlus_mul_le_logPlus2 (a * b)
      c,
    logPlus_mul_le_logPlus2 a b]

private theorem prod_pow_sub_one {F : Type} [Field F] [NumberField F] {r : ℕ}
    {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) : ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  simp only [ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff',
    not_exists, not_and_or, not_not] at h ⊢
  exact fun j => (h j).imp id fun hj => by omega

theorem absInl_ne_zero_and {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (δ : ℝ)
    (X : F) (R : FinPowAdd F r) (hR : R.Struct64 X)
    (h6 : δ * AbcStatement2.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement2.ht X - AbcStatement2.logarithmicRadical X)
    (h8 : (addOneMulAdd (finrank ℚ F) r : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ AbcStatement2.ht X) :
    absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c ≠ 0 ∧ absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m ≠ 0 ∧
      finrank ℚ F * (AbcStatement2.ht X - addOneMulAdd (finrank ℚ F) r * Arithmetic2.NSFactPrimeField.oneAddLog4 F) ≤
        Arithmetic2.logPlus (Algebra.norm ℤ (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c)) ∧
      finrank ℚ F * (Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev) + Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R
          Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow) + AbcStatement2.ht X * (δ - 6 / r) -
          addOneMulAdd (finrank ℚ F) r * Arithmetic2.NSFactPrimeField.oneAddLog4 F) ≤ Arithmetic2.logPlus (Algebra.norm ℤ (absInlEqGtRescaleBy R
              Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235)) ∧
      Arithmetic2.logPlus (Algebra.norm ℤ (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235)) ≤ 10 * finrank ℚ F * AbcStatement2.ht
          X := by
  obtain ⟨hna, hnb, hnc, hsa, x2, x3⟩ := R.hn
  have hL : 1 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F := one_le_oneAdd3 F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h9 : 2 * (r : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hr'
  have h10 : 0 ≤ (r : ℝ)⁻¹ := by positivity
  have h11 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have h14 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hE : (mul4 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp [mul4]
  have hC : (addOneMulAdd (finrank ℚ F) r : ℝ) =
      100 * ((mul4 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp [addOneMulAdd]
  have h15 : (r : ℝ) * (finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F) ≤ (r : ℝ) ^ 4 * (finrank ℚ F *
      Arithmetic2.NSFactPrimeField.oneAddLog4 F) :=
    mul_le_mul_of_nonneg_right h11 (by positivity)
  have h16 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * Arithmetic2.NSFactPrimeField.oneAddLog4 F := le_mul_of_one_le_right
      (by positivity) hL
  have h17 : (finrank ℚ F : ℝ) ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F := le_mul_of_one_le_right
      (by positivity) hL
  have h18 : 0 ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * Arithmetic2.NSFactPrimeField.oneAddLog4 F) := by positivity
  have h19 : (r : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ (r : ℝ) ^ 4 * Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
      mul_le_mul_of_nonneg_right h11 (by positivity)
  have h20 : 100 * ((finrank ℚ F : ℝ) + 1) * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ mul4 (finrank ℚ F) *
      Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
    mul_le_mul_of_nonneg_right (by rw [hE]; linarith) (by linarith)
  have h22 : (addOneMulAdd (finrank ℚ F) r : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F = 100 * (mul4 (finrank ℚ
      F) * Arithmetic2.NSFactPrimeField.oneAddLog4 F) +
      100 * (finrank ℚ F * ((r : ℝ) ^ 4 * Arithmetic2.NSFactPrimeField.oneAddLog4 F)) + 100 * ((r : ℝ) ^ 4 *
          Arithmetic2.NSFactPrimeField.oneAddLog4 F) := by
    rw [hC]; ring
  have hM₁ : R.powMulPow2 ≠ 0 := by
    simp only [FinPowAdd.powMulPow2]; positivity
  have hμ : (R.rescaleBy : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero x3 hM₁)
  have h24 : (R.rescaleBy : 𝓞 F) * R.powMulPow2 ≠ 0 := mul_ne_zero hμ (Int.cast_ne_zero.mpr hM₁)
  have zc : absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c = (R.rescaleBy : 𝓞 F) * R.powMulPow2 * R.c := rfl
  have h25 : absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev =
      ((R.rescaleBy * R.field80 ^ r * R.field57 * R.nb * R.field82 : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have fieldMulEqProdFinPow : (R.field57 : 𝓞 F) * R.a = R.prodPowDefProdPowEq * R.a₂ := R.fieldMulEqProdFinPow
    change (R.rescaleBy : 𝓞 F) * R.prodPowDefProdPowEq * R.powMulPow4 = _
    simp only [FinPowAdd.powMulPow4]; push_cast
    linear_combination (-((R.rescaleBy : 𝓞 F) * R.ζ ^ r * (R.field80 : 𝓞 F) ^ r * R.nb * R.field82)) * fieldMulEqProdFinPow
  have h26 : absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow =
      ((R.rescaleBy * R.field77 ^ r * R.field57 * R.nb * R.field82 : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have mulSubEq : (R.nb : 𝓞 F) * (R.c - R.a) = R.prodPowDef * R.b₂ := R.mulSubEq
    change (R.rescaleBy : 𝓞 F) * R.prodPowDef * R.powMulPowMulDef = _
    simp only [FinPowAdd.powMulPowMulDef]; push_cast
    linear_combination (-((R.rescaleBy : 𝓞 F) * R.ξ ^ r * (R.field77 : 𝓞 F) ^ r * R.field57 * R.field82)) * mulSubEq
  have h27 : Arithmetic2.logPlus R.M₀ ≤ ((finrank ℚ F : ℝ) + mul4 (finrank ℚ F)) * Arithmetic2.NSFactPrimeField.oneAddLog4
      F :=
    logPlus_le2 x3 (by linarith [hR.logAbsLe, hR.gcd])
  have x4 := logPlus_le2 hsa hR.logAbsField.1
  have lsb := logPlus_le2 x2 hR.logAbsFieldSub.1
  have x5 := logPlus_le2 hna hR.field77.1
  have x6 := logPlus_le2 hnb hR.field80.1
  have x7 := logPlus_le2 hnc hR.sc.1
  have x8 := mul_le_mul_of_nonneg_left x4 (Nat.cast_nonneg r)
  have x9 := mul_le_mul_of_nonneg_left lsb (Nat.cast_nonneg r)
  have h28 : Arithmetic2.logPlus R.rescaleBy ≤
      Arithmetic2.logPlus R.M₀ + Arithmetic2.logPlus (R.field77 ^ r * R.field80 ^ r * R.field57 * R.nb * R.field82) :=
    logPlus_mul_le_logPlus2 _ _
  have x10 := logPlus_mul_le_logPlus_add_logPlus_add (R.field77 ^ r) (R.field80 ^ r) R.field57 R.nb R.field82
  have x11 := logPlus_pow_le_mul_logPlus R.field77 r
  have x12 := logPlus_pow_le_mul_logPlus R.field80 r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + mul4 (finrank ℚ F)) * Arithmetic2.NSFactPrimeField.oneAddLog4
      F +
      3 * r * finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F + 6 * (r : ℝ) ^ 4 * finrank ℚ F *
          Arithmetic2.NSFactPrimeField.oneAddLog4 F := ⟨_, rfl⟩
  have h29 : Arithmetic2.logPlus (R.rescaleBy * R.field80 ^ r * R.field57 * R.nb * R.field82) ≤ K := by
    have := logPlus_mul_le_logPlus_add_logPlus_add R.rescaleBy (R.field80 ^ r) R.field57 R.nb R.field82
    linarith
  have Fbar : Arithmetic2.logPlus (R.rescaleBy * R.field77 ^ r * R.field57 * R.nb * R.field82) ≤ K := by
    have := logPlus_mul_le_logPlus_add_logPlus_add R.rescaleBy (R.field77 ^ r) R.field57 R.nb R.field82
    linarith
  have ha₀ : Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev) ≤ K + Arithmetic2.NSFactPrimeField.logMaxOne (R.a * R.ζ ^ r) := by
    rw [h25]; linarith [logMax_mul_le_logMax_add_logMax ((R.rescaleBy * R.field80 ^ r * R.field57 * R.nb * R.field82 : ℤ) : 𝓞 F)
      (R.a * R.ζ ^ r), logMax_eq_logPlus (F := F) (R.rescaleBy * R.field80 ^ r * R.field57 * R.nb * R.field82)]
  have hb₀ : Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow) ≤ K + Arithmetic2.NSFactPrimeField.logMaxOne ((R.c - R.a) * R.ξ ^ r) :=
      by
    rw [h26]; linarith [logMax_mul_le_logMax_add_logMax ((R.rescaleBy * R.field77 ^ r * R.field57 * R.nb * R.field82 : ℤ) : 𝓞 F)
      ((R.c - R.a) * R.ξ ^ r), logMax_eq_logPlus (F := F) (R.rescaleBy * R.field77 ^ r * R.field57 * R.nb * R.field82)]
  have h30 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have n746359 : (finrank ℚ F : ℝ) * Arithmetic2.NSFactPrimeField.logMaxOne (R.a * R.ζ ^ r) ≤ logNorm R.a + finrank ℚ F * (r *
      Arithmetic2.NSFactPrimeField.oneAddLog4 F) := by
    have := mul_le_mul_of_nonneg_left hR.logAbsField.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ h30] at this
  have h33 : (finrank ℚ F : ℝ) * Arithmetic2.NSFactPrimeField.logMaxOne ((R.c - R.a) * R.ξ ^ r) ≤
      logNorm (R.c - R.a) + finrank ℚ F * (r * Arithmetic2.NSFactPrimeField.oneAddLog4 F) := by
    have := mul_le_mul_of_nonneg_left hR.logAbsFieldSub.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ h30] at this
  have finPowAdd : logNorm R.a ≤ finrank ℚ F * (AbcStatement2.ht X + Arithmetic2.NSFactPrimeField.oneAddLog4 F + (3 * finrank ℚ F +
      1)) :=
    (zero_le_logNorm_and _ hR.ha).2.trans (by gcongr; exact hR.logMaxLeAdd)
  have ub : logNorm (R.c - R.a) ≤
      finrank ℚ F * (AbcStatement2.ht X + Arithmetic2.NSFactPrimeField.oneAddLog4 F + (3 * finrank ℚ F + 1) + 1) :=
    (zero_le_logNorm_and _ hR.hb).2.trans (by gcongr; exact hR.field171)
  have finPowAddOneImp : logNorm R.c ≤ finrank ℚ F * (AbcStatement2.ht X + Arithmetic2.NSFactPrimeField.oneAddLog4 F) :=
    (zero_le_logNorm_and _ R.hc).2.trans (by gcongr; exact hR.field31)
  have hU : R.prodPowDefProdPowEq ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.a₂) ?_
    rw [FinPowAdd.prodPowDefProdPowEq, ← R.fieldMulEqProdFinPow]; exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha
  have hV : R.prodPowDef ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.b₂) ?_
    rw [FinPowAdd.prodPowDef, ← R.mulSubEq]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb
  have hW : R.prodPowDefEqPow ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.c₂) ?_
    rw [FinPowAdd.prodPowDefEqPow, ← R.fieldMulEq]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc
  have hga := prod_pow_sub_one hU
  have hgb := prod_pow_sub_one hV
  have x13 := prod_pow_sub_one hW
  have hφ : logNorm R.prodPowSub = logNorm (∏ j, R.finPowAdd j ^ (ex r j - 1)) +
      logNorm (∏ j, R.ub j ^ (ex r j - 1)) + logNorm (∏ j, R.finPowAddOneImp j ^ (ex r j - 1)) := by
    rw [FinPowAdd.prodPowSub, logNorm_mul_eq_logNorm _ _ (mul_ne_zero hga hgb) x13,
      logNorm_mul_eq_logNorm _ _ hga hgb]
  have hψ : absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235 = R.prodPowSub := rfl
  refine ⟨by rw [zc]; exact mul_ne_zero h24 R.hc, pow_ne_zero _ hμ, ?_, ?_, ?_⟩
  ·
    have h1 := log_abs_le_logPlus (Algebra.norm ℤ (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c))
    change logNorm _ ≤ _ at h1
    rw [zc, logNorm_mul_eq_logNorm _ _ h24 R.hc] at h1
    rw [zc]
    have h2 : 3 * (finrank ℚ F : ℝ) + 1 ≤ addOneMulAdd (finrank ℚ F) r * Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
        by linarith
    linarith [(zero_le_logNorm_and _ h24).1, hR.field82, mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 := log_abs_le_logPlus (Algebra.norm ℤ (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235))
    change logNorm _ ≤ _ at h1
    rw [hψ] at h1 ⊢
    have h34 := hR.field77.2.2
    have h35 := hR.field80.2.2
    have h36 := hR.sc.2.2
    rw [div_eq_mul_inv] at h34 h35 h36 ⊢
    generalize (r : ℝ)⁻¹ = t at h34 h35 h36 h9 h10 ⊢
    have x14 := hR.field23
    have x15 := hR.field82
    have x16 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have x17 := mul_le_mul_of_nonneg_left ha₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have x18 := mul_le_mul_of_nonneg_left hb₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have ta := mul_le_mul_of_nonneg_left finPowAdd h10
    have tb := mul_le_mul_of_nonneg_left ub h10
    have x19 := mul_le_mul_of_nonneg_left finPowAddOneImp h10
    obtain ⟨x20, h37⟩ : ∃ x20 : ℝ, x20 = 2 * K + 2 * r * Arithmetic2.NSFactPrimeField.oneAddLog4 F + 10 * finrank ℚ F +
        6 +
        t * (6 * Arithmetic2.NSFactPrimeField.oneAddLog4 F + 12 * finrank ℚ F + 6) + 3 * Arithmetic2.NSFactPrimeField.oneAddLog4 F := ⟨_, rfl⟩
    have main : (finrank ℚ F : ℝ) * (Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev) + Arithmetic2.NSFactPrimeField.logMaxOne
        (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow)) +
        finrank ℚ F * (δ * AbcStatement2.ht X) - 6 * t * (finrank ℚ F * AbcStatement2.ht X) -
        finrank ℚ F * x20 ≤ logNorm R.prodPowSub := by
      rw [h37]; linarith
    have tX : 0 ≤ (1 - 2 * t) * (6 * Arithmetic2.NSFactPrimeField.oneAddLog4 F + 12 * finrank ℚ F + 6) :=
      mul_nonneg (sub_nonneg.2 h9) (by positivity)
    have h38 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
      le_mul_of_one_le_right (by positivity) hL
    have h39 : x20 ≤ addOneMulAdd (finrank ℚ F) r * Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
      rw [h37, hK]; linarith
    linarith [mul_le_mul_of_nonneg_left h39 (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 : Arithmetic2.logPlus (Algebra.norm ℤ (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.fn235)) ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.logMaxOne
        R.prodPowSub :=
      logPlus_norm_le_finrank _
    have h2 : Arithmetic2.NSFactPrimeField.logMaxOne R.prodPowSub ≤ Arithmetic2.NSFactPrimeField.logMaxOne (∏ j, R.finPowAdd j ^ (ex r j - 1)) +
        Arithmetic2.NSFactPrimeField.logMaxOne (∏ j, R.ub j ^ (ex r j - 1)) + Arithmetic2.NSFactPrimeField.logMaxOne (∏ j, R.finPowAddOneImp j ^ (ex r j - 1)) := by
      rw [FinPowAdd.prodPowSub]
      linarith [logMax_mul_le_logMax_add_logMax ((∏ j, R.finPowAdd j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.finPowAddOneImp j ^ (ex r j - 1)), logMax_mul_le_logMax_add_logMax (∏ j, R.finPowAdd j ^ (ex r j - 1))
        (∏ j, R.ub j ^ (ex r j - 1))]
    have x21 := hR.field77.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have x22 := hR.field80.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have x23 := hR.sc.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have Q : Arithmetic2.NSFactPrimeField.logMaxOne R.prodPowSub ≤ 10 * AbcStatement2.ht X := by
      linarith [hR.logMaxLeAdd, hR.field171, hR.field31]
    calc _ ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.logMaxOne R.prodPowSub := h1
      _ ≤ finrank ℚ F * (10 * AbcStatement2.ht X) := by gcongr
      _ = _ := by ring

end ExplicitBounds2.NSZeroLeOne
