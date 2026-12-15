import Arithmetic.ExplicitBounds.NSZeroLeOne.AddOneLeAddLogAndMul
import Arithmetic.ExplicitBounds.NSZeroLeOne.LogarithmicRadicalMulDivLeLogarithmic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds

section

noncomputable section

namespace ExplicitBounds2.NSZeroLeOne

open NumberField Module

section Complex

private theorem norm_mulDiv_norm_eq (z : ℂ) : ‖mulDivOne z‖ = 4 * ‖z‖ / ‖1 + z‖ ^ 2 := by
  simp [mulDivOne]

private theorem norm_mulDiv_norm_mul {z : ℂ} (hz : 2 ≤ ‖z‖) : ‖mulDivOne z‖ * ‖z‖ ≤ 16 := by
  have h : ‖z‖ ≤ ‖1 + z‖ + 1 := by simpa using norm_sub_le (1 + z) 1
  rw [norm_mulDiv_norm_eq, div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem norm_mulDiv_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖mulDivOne z‖ ≤ 16 * ‖z‖ := by
  have h : 1 ≤ ‖1 + z‖ + ‖z‖ := by simpa using norm_sub_le (1 + z) z
  rw [norm_mulDiv_norm_eq, div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (norm_nonneg z) (mul_nonneg (by linarith : 0 ≤ 2 * ‖1 + z‖ - 1)
    (by linarith : 0 ≤ 2 * ‖1 + z‖ + 1))]

private theorem norm_mulDiv_pow_add {d : ℕ} {z : ℂ} (hz : 2 * 16 ^ d < ‖z‖) :
    ∀ m < d, ‖mulDivOne^[m + 1] z‖ * ‖z‖ ≤ 16 ^ (m + 1) := by
  have h6 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero => intro _; simpa using norm_mulDiv_norm_mul (by linarith)
  | succ m ih =>
    intro hm
    have x4 := ih (by omega)
    have h8 : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hm
    have h10 : ‖mulDivOne^[m + 1] z‖ ≤ 1 / 2 := by
      by_contra! hc
      nlinarith
    rw [Function.iterate_succ_apply']
    calc ‖mulDivOne (mulDivOne^[m + 1] z)‖ * ‖z‖ ≤ 16 * ‖mulDivOne^[m + 1] z‖ * ‖z‖ := by
          gcongr; exact norm_mulDiv_norm_le h10
      _ ≤ 16 * 16 ^ (m + 1) := by rw [mul_assoc]; gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

private theorem norm_mulDiv_pow_norm {d i j : ℕ} {z : ℂ} (hij : i < j) (h10 : j ≤ i + d)
    (hi : 2 * 16 ^ d < ‖mulDivOne^[i] z‖) : ‖mulDivOne^[j] z‖ ≤ 2 * 16 ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + i := ⟨j - i - 1, by omega⟩
  rw [Function.iterate_add_apply]
  have hb := norm_mulDiv_pow_add hi m (by omega)
  have h8 : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
  have h6 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  by_contra! hc
  nlinarith

end Complex

private theorem mul_pow_le_exp (d : ℕ) :
    (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (16 : ℝ) ≤ Real.exp 1 ^ 3 :=
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  calc (2 : ℝ) * 16 ^ d ≤ Real.exp 1 * (Real.exp 1 ^ 3) ^ d := by
        gcongr; linarith
    _ = Real.exp (3 * d + 1) := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf

private theorem semiconj_mulDiv {K L : Type} [Field K] [Field L] (φ : K →+* L) :
    Function.Semiconj φ mulDivOne mulDivOne := fun X => by
  simp [mulDivOne, map_ofNat]

section Field

variable {F : Type} [Field F]

private theorem mulDiv_pow_eq_norm (w : InfinitePlace F) (k : ℕ) (x : F) :
    w (mulDivOne^[k] x) = ‖mulDivOne^[k] (w.embedding x)‖ := by
  rw [← InfinitePlace.norm_embedding_eq, (semiconj_mulDiv w.embedding).iterate_right k x]

variable [NumberField F]

private theorem ne_zero_and_ne_one_and_ne {X : F} (h : 5 ≤ AbcStatement2.ht X) :
    X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> unfold AbcStatement2.ht at h <;>
    norm_num [Height.logHeight₁_neg] at h

private theorem card_infinitePlace_le_finrank : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

private theorem mulDiv_pow_le_mul (x : F) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    w (mulDivOne^[k] x) ≤ 2 * 16 ^ finrank ℚ F := by
  by_contra! h
  choose g hg using fun k : Fin (finrank ℚ F + 1) => h k (Nat.lt_succ_iff.mp k.isLt)
  obtain ⟨i, j, h10, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simpa using Nat.lt_succ_of_le (card_infinitePlace_le_finrank (F := F)))
  wlog hij : i < j generalizing i j
  · exact this j i h10.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij) h10.symm)
  have hi := hg i
  have hj := hg j
  rw [mulDiv_pow_eq_norm] at hi hj
  rw [← heq] at hj
  exact (norm_mulDiv_pow_norm (Fin.lt_def.mp hij) (by omega) hi).not_gt hj

private theorem le_mulDiv_pow_and (x : F) (hx : 5 ≤ AbcStatement2.ht x) (k : ℕ) :
    AbcStatement2.ht x ≤ AbcStatement2.ht (mulDivOne^[k] x) ∧
      AbcStatement2.ht (mulDivOne^[k] x) + 5 ≤ 2 ^ k * (AbcStatement2.ht x + 5) ∧
      AbcStatement2.ht x - AbcStatement2.logarithmicRadical x - 7 * k ≤
        AbcStatement2.ht (mulDivOne^[k] x) - AbcStatement2.logarithmicRadical (mulDivOne^[k] x) := by
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id]
    rw [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨hle, x2, x3⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := ne_zero_and_ne_one_and_ne (hx.trans hle)
    have hH := mul_sub_le_mulDiv _ hm1
    have hN := logarithmicRadical_mulDiv_le_logarithmicRadical _ h0 h1 hm1
    rw [Function.iterate_succ_apply', pow_succ, Nat.cast_succ]
    refine ⟨by linarith [hH.1], by linarith [hH.2], by linarith [hH.1]⟩

end Field

private theorem div_pow_add_mul {d k : ℕ} (hk : k ≤ d) {δ h n H N : ℝ} (h9 : 0 ≤ δ)
    (hh : 5 ≤ h) (hn : n ≤ (1 - δ) * h) (hH : H + 5 ≤ 2 ^ k * (h + 5))
    (x3 : h - n - 7 * k ≤ H - N) : δ / 2 ^ (d + 2) * H - (7 * d + 5) ≤ H - N := by
  have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
  have h10 : (2 : ℝ) ^ k ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hk
  have h11 : H ≤ 2 ^ d * (h + 5) := by
    nlinarith [mul_le_mul_of_nonneg_right h10 (by linarith : (0 : ℝ) ≤ h + 5)]
  have hc : δ / 2 ^ (d + 2) * H ≤ δ * (h + 5) / 4 :=
    calc _ ≤ δ / 2 ^ (d + 2) * (2 ^ d * (h + 5)) := by gcongr
      _ = δ * (h + 5) / 4 := by rw [pow_add]; field_simp; ring
  nlinarith [mul_nonneg h9 (by linarith : 0 ≤ h)]

theorem ne_zero_and_ne_one_and_infinitePlace {F : Type} [Field F] [NumberField F] (x : F) (δ : ℝ)
    (h9 : 0 ≤ δ) (h10 : δ ≤ 1) (h11 : AbcStatement2.logarithmicRadical x ≤ (1 - δ) * AbcStatement2.ht x)
    (hx : 5 ≤ AbcStatement2.ht x) :
    ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
      AbcStatement2.ht x ≤ AbcStatement2.ht X ∧
      δ / 2 ^ (finrank ℚ F + 2) * AbcStatement2.ht X - (7 * finrank ℚ F + 5) ≤
        AbcStatement2.ht X - AbcStatement2.logarithmicRadical X := by
  obtain ⟨k, hk, hw⟩ := mulDiv_pow_le_mul x
  obtain ⟨hle, x2, x3⟩ := le_mulDiv_pow_and x hx k
  obtain ⟨h0, h1, -⟩ := ne_zero_and_ne_one_and_ne (hx.trans hle)
  exact ⟨mulDivOne^[k] x, h0, h1, fun w => (hw w).trans (mul_pow_le_exp _), hle,
    div_pow_add_mul hk h9 hx h11 x2 x3⟩

end ExplicitBounds2.NSZeroLeOne
