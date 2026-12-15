import Arithmetic.ExplicitBounds.NSZeroLeOne.AbsInlEqGtRescaleBy
import Arithmetic.ExplicitBounds.NSZeroLeOne.ZeroLeLogNormAnd
import Arithmetic.ExplicitBounds.LogPlusMulLeLogPlus

section

noncomputable section

namespace ExplicitBounds2.NSZeroLeOne

open NumberField Module
open CoreLib.JetTheory.NSCoprime (ex)

variable {F : Type} [Field F] [NumberField F]

private def fn171 (F : Type) [Field F] [NumberField F] (r : ℕ) : ℝ :=
  ((mul4 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) * Arithmetic2.NSFactPrimeField.oneAddLog4 F

private theorem addOne_finrank_mul_oneAdd (r : ℕ) :
    (addOneMulAdd (finrank ℚ F) r : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F = 100 * fn171 F r := by
  have h : (addOneMulAdd (finrank ℚ F) r : ℝ) =
      100 * ((mul4 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) := by
    simp only [addOneMulAdd]
    push_cast
    ring
  rw [fn171, h, mul_assoc]

private theorem one_le_finrank2 : (1 : ℝ) ≤ finrank ℚ F :=
  Nat.one_le_cast.mpr Module.finrank_pos

private theorem oneAdd_le_and_finrank {r : ℕ} (hr : 2 ≤ r) :
    Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ fn171 F r ∧ finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ fn171 F r ∧
      r * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ fn171 F r ∧
      r * finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ fn171 F r ∧
      (r : ℝ) ^ 4 * finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ fn171 F r ∧
      (r : ℝ) ^ 4 * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ fn171 F r ∧
      mul4 (finrank ℚ F) * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ fn171 F r := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h16 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ hr1 (by norm_num)
  have h1 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right h16 (by linarith)
  have h2 : (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    le_mul_of_one_le_left (by linarith) (hr1.trans h16)
  have key : ∀ c : ℝ, c ≤ (mul4 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4 →
      c * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ fn171 F r :=
    fun c hc => mul_le_mul_of_nonneg_right hc (by linarith [one_le_oneAdd3 F])
  have h6 := key 1 (by linarith)
  rw [one_mul] at h6
  refine ⟨h6, key _ (by linarith), key _ (by linarith),
    key _ (by linarith), key _ (by linarith), key _ (by linarith), key _ (by linarith)⟩

private theorem one_le12 {r : ℕ} (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

private theorem logMax_mul_le_logPlus (n : ℤ) (y : 𝓞 F) :
    Arithmetic2.NSFactPrimeField.logMaxOne ((n : 𝓞 F) * y) ≤ Arithmetic2.logPlus n + Arithmetic2.NSFactPrimeField.logMaxOne y := by
  have := logMax_mul_le_logMax_add_logMax (n : 𝓞 F) y
  rwa [logMax_eq_logPlus] at this

private theorem logMax_prod_pow_le {r : ℕ} (hr : 2 ≤ r) {u : Fin (r ^ 2 + 1) → 𝓞 F} {n : ℤ}
    {y : 𝓞 F} (h : LogAbsLe r u n y) :
    Arithmetic2.NSFactPrimeField.logMaxOne (∏ j, u j ^ ex r j) ≤ Arithmetic2.NSFactPrimeField.logMaxOne y + (r : ℝ) ^ 4 * Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧
      Arithmetic2.NSFactPrimeField.logMaxOne (∏ j, u j ^ (ex r j - 1)) ≤ Arithmetic2.NSFactPrimeField.logMaxOne y + (r : ℝ) ^ 4 * Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧
      ∀ j, Arithmetic2.NSFactPrimeField.logMaxOne (u j) ≤ Arithmetic2.NSFactPrimeField.logMaxOne y + (r : ℝ) ^ 4 * Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
  refine ⟨h.2.1 _ fun _ => le_rfl, h.2.1 _ fun _ => Nat.sub_le _ _, fun j => ?_⟩
  have := h.2.1 (Pi.single j 1) fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simpa using one_le12 hr i
    · simp [hij]
  rwa [show ∏ i, u i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = u j by
    simp [Pi.single_apply, pow_ite]] at this

private theorem logMax_mul_pow_le {r : ℕ} {ζ α y : 𝓞 F} {s : ℤ}
    (h : LogAbsLeFinrankMul r ζ α s y) (hy : y ≠ 0) :
    Arithmetic2.NSFactPrimeField.logMaxOne (y * ζ ^ r) ≤ Arithmetic2.NSFactPrimeField.logMaxOne y + r * Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
  have : logNorm y / finrank ℚ F ≤ Arithmetic2.NSFactPrimeField.logMaxOne y := by
    rw [div_le_iff₀ (by linarith [one_le_finrank2 (F := F)]), mul_comm]
    exact (zero_le_logNorm_and y hy).2
  exact h.2.1.trans (add_le_add_left this _)

section Sec116

variable {r : ℕ} {X : F} {R : FinPowAdd F r}

private theorem logMax_le_add_mul (hr : 2 ≤ r) (hR : R.Struct64 X) :
    Arithmetic2.NSFactPrimeField.logMaxOne R.a ≤ AbcStatement2.ht X + 6 * fn171 F r ∧
      Arithmetic2.NSFactPrimeField.logMaxOne (R.c - R.a) ≤ AbcStatement2.ht X + 6 * fn171 F r ∧
      Arithmetic2.NSFactPrimeField.logMaxOne R.c ≤ AbcStatement2.ht X + 6 * fn171 F r := by
  obtain ⟨h6, x2, -⟩ := oneAdd_le_and_finrank (F := F) hr
  have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
    le_mul_of_one_le_right (by positivity) (one_le_oneAdd3 F)
  have := one_le_oneAdd3 F
  exact ⟨by linarith [hR.logMaxLeAdd], by linarith [hR.field171], by linarith [hR.field31]⟩

private theorem logPlus_field_pow_le (hr : 2 ≤ r) (hR : R.Struct64 X) :
    Arithmetic2.logPlus (R.field77 ^ r) ≤ fn171 F r ∧ Arithmetic2.logPlus (R.field80 ^ r) ≤ fn171 F r ∧
      Arithmetic2.logPlus R.field57 ≤ fn171 F r ∧ Arithmetic2.logPlus R.nb ≤ fn171 F r ∧
      Arithmetic2.logPlus R.field82 ≤ fn171 F r ∧ Arithmetic2.logPlus R.M₀ ≤ 2 * fn171 F r := by
  obtain ⟨-, x2, -, x14, x15, -, x3⟩ := oneAdd_le_and_finrank (F := F) hr
  obtain ⟨hna, hnb, hnc, hsa, x16, h16⟩ := R.hn
  have x17 (s : ℤ) (hs : s ≠ 0) (h : Real.log |(s : ℝ)| ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F) :
      Arithmetic2.logPlus (s ^ r) ≤ fn171 F r := by
    have := logPlus_pow_le_mul_logPlus s r
    rw [logPlus_eq_log_abs _ hs] at this
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hint (s : ℤ) (hs : s ≠ 0)
      (h : Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F) :
      Arithmetic2.logPlus s ≤ fn171 F r := by
    rw [logPlus_eq_log_abs _ hs]
    linarith
  refine ⟨x17 _ hsa hR.logAbsField.1, x17 _ x16 hR.logAbsFieldSub.1, hint _ hna hR.field77.1, hint _ hnb hR.field80.1,
    hint _ hnc hR.sc.1, ?_⟩
  rw [logPlus_eq_log_abs _ h16]
  linarith [hR.logAbsLe, hR.gcd]

private theorem logPlus_powMul_le_mul (hr : 2 ≤ r) (hR : R.Struct64 X) :
    Arithmetic2.logPlus R.powMulPow2 ≤ 5 * fn171 F r ∧ Arithmetic2.logPlus R.rescaleBy ≤ 7 * fn171 F r := by
  obtain ⟨x4, x5, x6, x7, x8, x9⟩ := logPlus_field_pow_le hr hR
  have h : Arithmetic2.logPlus R.powMulPow2 ≤ 5 * fn171 F r := by
    unfold FinPowAdd.powMulPow2
    linarith [logPlus_mul_le_logPlus2 (R.field77 ^ r * R.field80 ^ r * R.field57 * R.nb) R.field82,
      logPlus_mul_le_logPlus2 (R.field77 ^ r * R.field80 ^ r * R.field57) R.nb, logPlus_mul_le_logPlus2 (R.field77 ^ r * R.field80 ^ r) R.field57,
      logPlus_mul_le_logPlus2 (R.field77 ^ r) (R.field80 ^ r)]
  refine ⟨h, ?_⟩
  unfold FinPowAdd.rescaleBy
  linarith [logPlus_mul_le_logPlus2 R.M₀ R.powMulPow2]

private theorem logMax_absInl_inlZero_le (hr : 2 ≤ r) (hR : R.Struct64 X) :
    Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev) ≤ AbcStatement2.ht X / r + 4 * fn171 F r ∧
      Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev) ≤ AbcStatement2.ht X / r + 4 * fn171 F r := by
  obtain ⟨hla, hlb, -⟩ := logMax_le_add_mul hr hR
  obtain ⟨h6, x2, -⟩ := oneAdd_le_and_finrank (F := F) hr
  have h16 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hT : 0 ≤ fn171 F r := by linarith [one_le_oneAdd3 F]
  have x14 (y : 𝓞 F) (hy : Arithmetic2.NSFactPrimeField.logMaxOne y ≤ AbcStatement2.ht X + 6 * fn171 F r) :
      Arithmetic2.NSFactPrimeField.logMaxOne y / r ≤ AbcStatement2.ht X / r + 3 * fn171 F r := by
    have h2 : 6 * fn171 F r / r ≤ 3 * fn171 F r := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left h16 hT]
    calc Arithmetic2.NSFactPrimeField.logMaxOne y / r ≤ (AbcStatement2.ht X + 6 * fn171 F r) / r :=
          div_le_div_of_nonneg_right hy (by linarith)
      _ = AbcStatement2.ht X / r + 6 * fn171 F r / r := add_div _ _ _
      _ ≤ AbcStatement2.ht X / r + 3 * fn171 F r := add_le_add_right h2 _
  constructor
  · calc Arithmetic2.NSFactPrimeField.logMaxOne R.α ≤ Arithmetic2.NSFactPrimeField.logMaxOne R.a / r + finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F := hR.logAbsField.2.2
      _ ≤ AbcStatement2.ht X / r + 3 * fn171 F r + fn171 F r := add_le_add (x14 _ hla) x2
      _ = AbcStatement2.ht X / r + 4 * fn171 F r := by ring
  · calc Arithmetic2.NSFactPrimeField.logMaxOne R.β ≤ Arithmetic2.NSFactPrimeField.logMaxOne (R.c - R.a) / r + finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F := hR.logAbsFieldSub.2.2
      _ ≤ AbcStatement2.ht X / r + 3 * fn171 F r + fn171 F r := add_le_add (x14 _ hlb) x2
      _ = AbcStatement2.ht X / r + 4 * fn171 F r := by ring

private theorem logMax_mul_pow_le_add_mul_and (hr : 2 ≤ r) (hR : R.Struct64 X) :
    Arithmetic2.NSFactPrimeField.logMaxOne (R.a * R.ζ ^ r) ≤ AbcStatement2.ht X + 7 * fn171 F r ∧
      Arithmetic2.NSFactPrimeField.logMaxOne ((R.c - R.a) * R.ξ ^ r) ≤ AbcStatement2.ht X + 7 * fn171 F r := by
  obtain ⟨hla, hlb, -⟩ := logMax_le_add_mul hr hR
  obtain ⟨-, -, x14, -⟩ := oneAdd_le_and_finrank (F := F) hr
  exact ⟨by linarith [logMax_mul_pow_le hR.logAbsField hR.ha],
    by linarith [logMax_mul_pow_le hR.logAbsFieldSub hR.hb]⟩

private theorem logMax_absInl_inlAbbrev_le (hr : 2 ≤ r) (hR : R.Struct64 X) :
    Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev) ≤ AbcStatement2.ht X + 18 * fn171 F r ∧
      Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow) ≤ AbcStatement2.ht X + 18 * fn171 F r := by
  obtain ⟨x4, x5, x6, x7, x8, -⟩ := logPlus_field_pow_le hr hR
  obtain ⟨-, x10⟩ := logPlus_powMul_le_mul hr hR
  obtain ⟨x11, x12⟩ := logMax_mul_pow_le_add_mul_and hr hR
  constructor
  · have e : absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev =
        ((R.rescaleBy * (R.field80 ^ r * R.nb * R.field82 * R.field57) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      change (R.rescaleBy : 𝓞 F) * R.prodPowDefProdPowEq * R.powMulPow4 = _
      unfold FinPowAdd.powMulPow4 FinPowAdd.prodPowDefProdPowEq
      push_cast
      linear_combination (-((R.rescaleBy : 𝓞 F) * R.ζ ^ r * (R.field80 : 𝓞 F) ^ r * R.nb * R.field82)) * R.fieldMulEqProdFinPow
    rw [e]
    linarith [logMax_mul_le_logPlus (R.rescaleBy * (R.field80 ^ r * R.nb * R.field82 * R.field57)) (R.a * R.ζ ^ r),
      logPlus_mul_le_logPlus2 R.rescaleBy (R.field80 ^ r * R.nb * R.field82 * R.field57),
      logPlus_mul_le_logPlus2 (R.field80 ^ r * R.nb * R.field82) R.field57,
      logPlus_mul_le_logPlus2 (R.field80 ^ r * R.nb) R.field82, logPlus_mul_le_logPlus2 (R.field80 ^ r) R.nb]
  · have e : absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow =
        ((R.rescaleBy * (R.field77 ^ r * R.field57 * R.field82 * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      change (R.rescaleBy : 𝓞 F) * R.prodPowDef * R.powMulPowMulDef = _
      unfold FinPowAdd.powMulPowMulDef FinPowAdd.prodPowDef
      push_cast
      linear_combination (-((R.rescaleBy : 𝓞 F) * R.ξ ^ r * (R.field77 : 𝓞 F) ^ r * R.field57 * R.field82)) * R.mulSubEq
    rw [e]
    linarith [logMax_mul_le_logPlus (R.rescaleBy * (R.field77 ^ r * R.field57 * R.field82 * R.nb)) ((R.c - R.a) * R.ξ ^ r),
      logPlus_mul_le_logPlus2 R.rescaleBy (R.field77 ^ r * R.field57 * R.field82 * R.nb),
      logPlus_mul_le_logPlus2 (R.field77 ^ r * R.field57 * R.field82) R.nb,
      logPlus_mul_le_logPlus2 (R.field77 ^ r * R.field57) R.field82, logPlus_mul_le_logPlus2 (R.field77 ^ r) R.field57]

private theorem logMax_absInl_le_add (hr : 2 ≤ r) (hR : R.Struct64 X) :
    Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a) ≤ AbcStatement2.ht X + 18 * fn171 F r ∧
      Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.b) ≤ AbcStatement2.ht X + 18 * fn171 F r ∧
      Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c) ≤ AbcStatement2.ht X + 18 * fn171 F r ∧
      Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m) ≤ 14 * fn171 F r := by
  obtain ⟨hla, hlb, hlc⟩ := logMax_le_add_mul hr hR
  obtain ⟨x14, x10⟩ := logPlus_powMul_le_mul hr hR
  have h (y : 𝓞 F) (hy : Arithmetic2.NSFactPrimeField.logMaxOne y ≤ AbcStatement2.ht X + 6 * fn171 F r) :
      Arithmetic2.NSFactPrimeField.logMaxOne ((R.rescaleBy : 𝓞 F) * (R.powMulPow2 : 𝓞 F) * y) ≤
        AbcStatement2.ht X + 18 * fn171 F r := by
    rw [← Int.cast_mul]
    linarith [logMax_mul_le_logPlus (R.rescaleBy * R.powMulPow2) y, logPlus_mul_le_logPlus2 R.rescaleBy R.powMulPow2]
  refine ⟨h _ hla, h _ hlb, h _ hlc, ?_⟩
  change Arithmetic2.NSFactPrimeField.logMaxOne ((R.rescaleBy : 𝓞 F) ^ 2) ≤ _
  rw [← Int.cast_pow, logMax_eq_logPlus]
  have := logPlus_pow_le_mul_logPlus R.rescaleBy 2
  norm_num at this
  linarith

private theorem logMax_powMul_le_finrank (hr : 2 ≤ r) (hR : R.Struct64 X) :
    Arithmetic2.NSFactPrimeField.logMaxOne R.powMulPow4 ≤ finrank ℚ F * AbcStatement2.ht X + 11 * (finrank ℚ F * fn171 F r) ∧
      Arithmetic2.NSFactPrimeField.logMaxOne R.powMulPowMulDef ≤ finrank ℚ F * AbcStatement2.ht X + 11 * (finrank ℚ F * fn171 F r) ∧
      Arithmetic2.NSFactPrimeField.logMaxOne R.powMulPow3 ≤ finrank ℚ F * AbcStatement2.ht X + 12 * (finrank ℚ F * fn171 F r) := by
  obtain ⟨h6, -, -, -, -, x13, -⟩ := oneAdd_le_and_finrank (F := F) hr
  obtain ⟨x4, x5, x6, x7, x8, -⟩ := logPlus_field_pow_le hr hR
  obtain ⟨hla, hlb, hlc⟩ := logMax_le_add_mul hr hR
  obtain ⟨x11, x12⟩ := logMax_mul_pow_le_add_mul_and hr hR
  obtain ⟨hU, -⟩ := logMax_prod_pow_le hr hR.field77
  obtain ⟨hV, -⟩ := logMax_prod_pow_le hr hR.field80
  obtain ⟨hW, -⟩ := logMax_prod_pow_le hr hR.sc
  obtain ⟨hna, hnb, hnc, -⟩ := R.hn
  have hd := one_le_finrank2 (F := F)
  have h16 : (0 : ℝ) ≤ finrank ℚ F - 1 := by linarith
  have h8 : fn171 F r ≤ finrank ℚ F * fn171 F r :=
    le_mul_of_one_le_left (by linarith [one_le_oneAdd3 F]) hd
  have x14 : ∏ j, R.finPowAdd j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.fieldMulEqProdFinPow ▸ mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha)
  have hV0 : ∏ j, R.ub j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.mulSubEq ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb)
  have x15 : ∏ j, R.finPowAddOneImp j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.fieldMulEq ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc)
  have la₂ : Arithmetic2.NSFactPrimeField.logMaxOne (R.ζ ^ r * R.a₂) ≤
      finrank ℚ F * AbcStatement2.ht X + 8 * (finrank ℚ F * fn171 F r) := by
    have := logMax_le_logMax_mul (R.ζ ^ r * R.a₂) _ x14
    rw [show R.ζ ^ r * R.a₂ * ∏ j, R.finPowAdd j ^ ex r j = (R.field57 : 𝓞 F) * (R.a * R.ζ ^ r) by
      linear_combination (-(R.ζ ^ r)) * R.fieldMulEqProdFinPow] at this
    linarith [logMax_mul_le_logPlus R.field57 (R.a * R.ζ ^ r),
      mul_le_mul_of_nonneg_left (hU.trans (by linarith : _ ≤ AbcStatement2.ht X + 7 * fn171 F r)) h16]
  have lb₂ : Arithmetic2.NSFactPrimeField.logMaxOne (R.ξ ^ r * R.b₂) ≤
      finrank ℚ F * AbcStatement2.ht X + 8 * (finrank ℚ F * fn171 F r) := by
    have := logMax_le_logMax_mul (R.ξ ^ r * R.b₂) _ hV0
    rw [show R.ξ ^ r * R.b₂ * ∏ j, R.ub j ^ ex r j = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) by
      linear_combination (-(R.ξ ^ r)) * R.mulSubEq] at this
    linarith [logMax_mul_le_logPlus R.nb ((R.c - R.a) * R.ξ ^ r),
      mul_le_mul_of_nonneg_left (hV.trans (by linarith : _ ≤ AbcStatement2.ht X + 7 * fn171 F r)) h16]
  have h17 : Arithmetic2.NSFactPrimeField.logMaxOne R.c₂ ≤ finrank ℚ F * AbcStatement2.ht X + 8 * (finrank ℚ F * fn171 F r) := by
    have := logMax_le_logMax_mul R.c₂ _ x15
    rw [show R.c₂ * ∏ j, R.finPowAddOneImp j ^ ex r j = (R.field82 : 𝓞 F) * R.c by rw [R.fieldMulEq, mul_comm]] at this
    linarith [logMax_mul_le_logPlus R.field82 R.c, one_le_oneAdd3 F,
      mul_le_mul_of_nonneg_left (hW.trans (by linarith : _ ≤ AbcStatement2.ht X + 7 * fn171 F r)) h16]
  refine ⟨?_, ?_, ?_⟩
  · rw [show R.powMulPow4 = ((R.field80 ^ r * R.nb * R.field82 : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) by
      unfold FinPowAdd.powMulPow4; push_cast; ring]
    linarith [logMax_mul_le_logPlus (R.field80 ^ r * R.nb * R.field82) (R.ζ ^ r * R.a₂),
      logPlus_mul_le_logPlus2 (R.field80 ^ r * R.nb) R.field82, logPlus_mul_le_logPlus2 (R.field80 ^ r) R.nb]
  · rw [show R.powMulPowMulDef = ((R.field77 ^ r * R.field57 * R.field82 : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) by
      unfold FinPowAdd.powMulPowMulDef; push_cast; ring]
    linarith [logMax_mul_le_logPlus (R.field77 ^ r * R.field57 * R.field82) (R.ξ ^ r * R.b₂),
      logPlus_mul_le_logPlus2 (R.field77 ^ r * R.field57) R.field82, logPlus_mul_le_logPlus2 (R.field77 ^ r) R.field57]
  · rw [show R.powMulPow3 = ((R.field77 ^ r * R.field80 ^ r * R.field57 * R.nb : ℤ) : 𝓞 F) * R.c₂ by
      unfold FinPowAdd.powMulPow3; push_cast; ring]
    linarith [logMax_mul_le_logPlus (R.field77 ^ r * R.field80 ^ r * R.field57 * R.nb) R.c₂,
      logPlus_mul_le_logPlus2 (R.field77 ^ r * R.field80 ^ r * R.field57) R.nb, logPlus_mul_le_logPlus2 (R.field77 ^ r * R.field80 ^ r) R.field57,
      logPlus_mul_le_logPlus2 (R.field77 ^ r) (R.field80 ^ r)]

private theorem logMax_le_mul_finrank (hr : 2 ≤ r) (hR : R.Struct64 X) :
    Arithmetic2.NSFactPrimeField.logMaxOne R.t₀ ≤ 2 * (finrank ℚ F * AbcStatement2.ht X) + 11 * (finrank ℚ F * fn171 F r) ∧
      Arithmetic2.NSFactPrimeField.logMaxOne (R.s₀ + R.t₀) ≤
        2 * (finrank ℚ F * AbcStatement2.ht X) + 12 * (finrank ℚ F * fn171 F r) := by
  obtain ⟨h6, x2, -, -, -, -, x3⟩ := oneAdd_le_and_finrank (F := F) hr
  obtain ⟨-, -, -, -, -, x9⟩ := logPlus_field_pow_le hr hR
  obtain ⟨hla, -, hlc⟩ := logMax_le_add_mul hr hR
  have hd := one_le_finrank2 (F := F)
  have h8 : fn171 F r ≤ finrank ℚ F * fn171 F r :=
    le_mul_of_one_le_left (by linarith [one_le_oneAdd3 F]) hd
  have hc := mul_le_mul_of_nonneg_left hR.field31 (by linarith : (0 : ℝ) ≤ finrank ℚ F)
  have hc0 := mul_nonneg (by linarith : (0 : ℝ) ≤ finrank ℚ F) (zero_le_logMax2 R.c)
  have ls₀ : Arithmetic2.NSFactPrimeField.logMaxOne R.s₀ ≤ finrank ℚ F * AbcStatement2.ht X + 2 * (finrank ℚ F * fn171 F r) := by
    linarith [hR.logMaxLeFinrank]
  have h9 : Arithmetic2.NSFactPrimeField.logMaxOne R.t₀ ≤
      2 * (finrank ℚ F * AbcStatement2.ht X) + 11 * (finrank ℚ F * fn171 F r) := by
    have := logMax_le_logMax_mul R.t₀ R.c R.hc
    rw [show R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) by linear_combination R.mulAddMul9] at this
    have hsum := logMax_add_le_max_logMax_add_one (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [logMax_eq_logPlus, logMax_sub_eq_logMax] at hsum
    linarith [max_le_add_of_nonneg (zero_le_logPlus R.M₀) (zero_le_logMax2 (R.s₀ * R.a)),
      logMax_mul_le_logMax_add_logMax R.s₀ R.a, mul_le_mul_of_nonneg_left hlc (by linarith : (0 : ℝ) ≤ finrank ℚ F - 1),
      one_le_oneAdd3 F]
  have hmax : max (Arithmetic2.NSFactPrimeField.logMaxOne R.s₀) (Arithmetic2.NSFactPrimeField.logMaxOne R.t₀) ≤
      2 * (finrank ℚ F * AbcStatement2.ht X) + 11 * (finrank ℚ F * fn171 F r) :=
    max_le (by linarith [one_le_oneAdd3 F]) h9
  exact ⟨h9, by linarith [logMax_add_le_max_logMax_add_one R.s₀ R.t₀, one_le_oneAdd3 F]⟩

private theorem logMax_absInl_le_mul (hr : 2 ≤ r) (hR : R.Struct64 X)
    (h10 : 100 * fn171 F r ≤ AbcStatement2.ht X) (x : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r) :
    Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R x) ≤ 10 * finrank ℚ F * AbcStatement2.ht X := by
  obtain ⟨h6, -, -, -, -, x13, -⟩ := oneAdd_le_and_finrank (F := F) hr
  obtain ⟨hla, hlb, hlc⟩ := logMax_le_add_mul hr hR
  obtain ⟨h11, h14⟩ := logMax_absInl_inlAbbrev_le hr hR
  obtain ⟨la, lb, lc, lm⟩ := logMax_absInl_le_add hr hR
  obtain ⟨la₁, lb₁, x14⟩ := logMax_powMul_le_finrank hr hR
  obtain ⟨h9, h16⟩ := logMax_le_mul_finrank hr hR
  obtain ⟨-, ga, finPowAdd⟩ := logMax_prod_pow_le hr hR.field77
  obtain ⟨-, gb, ub⟩ := logMax_prod_pow_le hr hR.field80
  obtain ⟨-, gc, finPowAddOneImp⟩ := logMax_prod_pow_le hr hR.sc
  have hd := one_le_finrank2 (F := F)
  have hL := one_le_oneAdd3 F
  have hT : 0 ≤ fn171 F r := by linarith
  have hH : 0 ≤ AbcStatement2.ht X := by linarith
  have h8 : fn171 F r ≤ finrank ℚ F * fn171 F r := le_mul_of_one_le_left hT hd
  have h17 : AbcStatement2.ht X ≤ finrank ℚ F * AbcStatement2.ht X := le_mul_of_one_le_left hH hd
  have h18 : 100 * (finrank ℚ F * fn171 F r) ≤ finrank ℚ F * AbcStatement2.ht X := by
    linarith [mul_le_mul_of_nonneg_left h10 (by linarith : (0 : ℝ) ≤ finrank ℚ F)]
  obtain ⟨lα, h15⟩ : Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev) ≤ AbcStatement2.ht X + 4 * fn171 F r ∧
      Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev) ≤ AbcStatement2.ht X + 4 * fn171 F r := by
    have h19 : AbcStatement2.ht X / r ≤ AbcStatement2.ht X :=
      div_le_self hH (by exact_mod_cast (by omega : 1 ≤ r))
    obtain ⟨lα, h15⟩ := logMax_absInl_inlZero_le hr hR
    exact ⟨lα.trans (add_le_add_left h19 _), h15.trans (add_le_add_left h19 _)⟩
  rcases x with i | i | ⟨v, j⟩
  · fin_cases i
    · exact lα.trans (by linarith)
    · exact h15.trans (by linarith)
    · exact h11.trans (by linarith)
    · exact h14.trans (by linarith)
    · exact la.trans (by linarith)
    · exact lb.trans (by linarith)
    · exact lc.trans (by linarith)
    · exact lm.trans (by linarith)
    · exact h9.trans (by linarith)
    · exact h16.trans (by linarith)
    · change Arithmetic2.NSFactPrimeField.logMaxOne R.prodPowSub ≤ _
      unfold FinPowAdd.prodPowSub
      linarith [logMax_mul_le_logMax_add_logMax ((∏ j, R.finPowAdd j ^ (ex r j - 1)) * ∏ j, R.ub j ^ (ex r j - 1))
          (∏ j, R.finPowAddOneImp j ^ (ex r j - 1)),
        logMax_mul_le_logMax_add_logMax (∏ j, R.finPowAdd j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))]
  · fin_cases i
    · change Arithmetic2.NSFactPrimeField.logMaxOne (R.t₀ * R.powMulPowMulDef * R.powMulPow3) ≤ _
      linarith [logMax_mul_le_logMax_add_logMax (R.t₀ * R.powMulPowMulDef) R.powMulPow3, logMax_mul_le_logMax_add_logMax R.t₀ R.powMulPowMulDef]
    · change Arithmetic2.NSFactPrimeField.logMaxOne ((R.s₀ + R.t₀) * R.powMulPow4 * R.powMulPow3) ≤ _
      linarith [logMax_mul_le_logMax_add_logMax ((R.s₀ + R.t₀) * R.powMulPow4) R.powMulPow3,
        logMax_mul_le_logMax_add_logMax (R.s₀ + R.t₀) R.powMulPow4]
    · change Arithmetic2.NSFactPrimeField.logMaxOne (R.t₀ * R.powMulPowMulDef * R.powMulPow4 -
        (R.s₀ + R.t₀) * R.powMulPow4 * R.powMulPowMulDef) ≤ _
      have hsub := logMax_add_le_max_logMax_add_one (R.t₀ * R.powMulPowMulDef * R.powMulPow4)
        (-((R.s₀ + R.t₀) * R.powMulPow4 * R.powMulPowMulDef))
      rw [logMax_sub_eq_logMax, ← sub_eq_add_neg] at hsub
      have hmax : max (Arithmetic2.NSFactPrimeField.logMaxOne (R.t₀ * R.powMulPowMulDef * R.powMulPow4))
          (Arithmetic2.NSFactPrimeField.logMaxOne ((R.s₀ + R.t₀) * R.powMulPow4 * R.powMulPowMulDef)) ≤
          4 * (finrank ℚ F * AbcStatement2.ht X) + 34 * (finrank ℚ F * fn171 F r) :=
        max_le
          (by linarith [logMax_mul_le_logMax_add_logMax (R.t₀ * R.powMulPowMulDef) R.powMulPow4, logMax_mul_le_logMax_add_logMax R.t₀ R.powMulPowMulDef])
          (by linarith [logMax_mul_le_logMax_add_logMax ((R.s₀ + R.t₀) * R.powMulPow4) R.powMulPowMulDef,
            logMax_mul_le_logMax_add_logMax (R.s₀ + R.t₀) R.powMulPow4])
      linarith
  · fin_cases v
    · exact (finPowAdd j).trans (by linarith)
    · exact (ub j).trans (by linarith)
    · exact (finPowAddOneImp j).trans (by linarith)

end Sec116

theorem logMax_absInl_le_mul_finrank_mul_and {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (X : F)
    (R : FinPowAdd F r) (hR : R.Struct64 X)
    (h10 : (addOneMulAdd (finrank ℚ F) r : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ AbcStatement2.ht X) :
    (∀ x, Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R x) ≤ 10 * finrank ℚ F * AbcStatement2.ht X) ∧
      (∀ x ∈ ({Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.b, Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c} :
          Set (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r)),
        Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R x) ≤ AbcStatement2.ht X + addOneMulAdd (finrank ℚ F) r * Arithmetic2.NSFactPrimeField.oneAddLog4 F) ∧
      (Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev) ≤
          AbcStatement2.ht X / r + addOneMulAdd (finrank ℚ F) r * Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧
        Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev) ≤
          AbcStatement2.ht X / r + addOneMulAdd (finrank ℚ F) r * Arithmetic2.NSFactPrimeField.oneAddLog4 F) ∧
      Arithmetic2.NSFactPrimeField.logMaxOne (absInlEqGtRescaleBy R Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m) ≤ addOneMulAdd (finrank ℚ F) r * Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
  rw [addOne_finrank_mul_oneAdd] at h10 ⊢
  obtain ⟨h11, h14⟩ := logMax_absInl_inlAbbrev_le hr hR
  obtain ⟨la, lb, lc, lm⟩ := logMax_absInl_le_add hr hR
  have hT : 0 ≤ fn171 F r := by
    linarith [(oneAdd_le_and_finrank (F := F) hr).1, one_le_oneAdd3 F]
  refine ⟨logMax_absInl_le_mul hr hR h10, fun x hx => ?_, ?_, by linarith⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
  · have h4 : 4 * fn171 F r ≤ 100 * fn171 F r := by linarith
    obtain ⟨lα, h15⟩ := logMax_absInl_inlZero_le hr hR
    exact ⟨lα.trans (add_le_add_right h4 _), h15.trans (add_le_add_right h4 _)⟩

end ExplicitBounds2.NSZeroLeOne
