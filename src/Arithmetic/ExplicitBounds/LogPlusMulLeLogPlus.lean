import Arithmetic.NSFactPrimeField.FinPowAddOneNamespace
import Arithmetic.ZeroLeLogarithmicRadical

section

namespace ExplicitBounds2

open NumberField

theorem AbcStatement2.Pred7.mono {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : AbcStatement2.Pred7 d ε A) :
    AbcStatement2.Pred7 d ε' A := by
  intro F _ _ hF x h0 h1
  have := mul_le_mul_of_nonneg_right hε (Arithmetic2.zero_le_logarithmicRadical x)
  linarith [h F hF x h0 h1]

theorem mul_pow_le_mulPow_and_mul_le {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ ∧ 50 * d ≤ Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ ∧
      ∀ j < d + 1, Arithmetic2.NSFactPrimeField.absZeroEq26 d s l m κ j ≤ Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s + 1) + Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1) := by
    unfold Arithmetic2.NSFactPrimeField.mulAddOne4; positivity
  have h2 : 100 * d * r ^ 4 ≤ Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s + 1) + Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1) ≤
      Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj.le))

theorem mul_sum_mem_range_renamingGroup_add_one {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    7 * d * ∑ i ∈ Finset.range j, Arithmetic2.NSFactPrimeField.RenamingGroup d κ (i + 1) ≤ Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1 + 1) = 8 * d * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1) := by
      unfold Arithmetic2.NSFactPrimeField.RenamingGroup; ring
    have := Nat.le_mul_of_pos_left (Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem renamingGroup_le_renamingGroup2 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) :
    Arithmetic2.NSFactPrimeField.RenamingGroup d κ i ≤ Arithmetic2.NSFactPrimeField.RenamingGroup d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem mul_add_one_le_renamingGroup_add_one {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    8 * d * (κ + 1) ≤ Arithmetic2.NSFactPrimeField.RenamingGroup d κ (j + 1) := by
  simpa [Arithmetic2.NSFactPrimeField.RenamingGroup] using renamingGroup_le_renamingGroup2 hd κ (show 1 ≤ j + 1 by omega)

theorem zero_le_logPlus (x : ℤ) : 0 ≤ Arithmetic2.logPlus x :=
  Real.log_nonneg (le_max_left _ _)

theorem zero_le_logMax2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ Arithmetic2.NSFactPrimeField.logMaxOne x :=
  Real.log_nonneg (le_max_left _ _)

theorem one_le_oneAdd3 (F : Type) [Field F] [NumberField F] :
    1 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg this
  unfold Arithmetic2.NSFactPrimeField.oneAddLog4
  linarith

theorem logPlus_mul_le_logPlus2 (x y : ℤ) : Arithmetic2.logPlus (x * y) ≤ Arithmetic2.logPlus x + Arithmetic2.logPlus y := by
  unfold Arithmetic2.logPlus
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem aux227 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← Algebra.coe_norm_int x]
    simp
  rw [h, Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ,
    ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem logPlus_norm_le_finrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    Arithmetic2.logPlus (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * Arithmetic2.NSFactPrimeField.logMaxOne x := by
  unfold Arithmetic2.logPlus Arithmetic2.NSFactPrimeField.logMaxOne
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
    (max_le (one_le_pow₀ (le_max_left _ _)) ((aux227 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem logMax_le3 {F : Type} [Field F] [NumberField F] {c : ℤ} (hc : |c| ≤ 3) :
    Arithmetic2.NSFactPrimeField.logMaxOne (c : 𝓞 F) ≤ 2 := by
  have h1 : house ((c : 𝓞 F) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : canonicalEmbedding F ((c : 𝓞 F) : F) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house ((c : 𝓞 F) : F)) by positivity)
  have h3 : max 1 (house ((c : 𝓞 F) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold Arithmetic2.NSFactPrimeField.logMaxOne
  linarith

end ExplicitBounds2
