import Arithmetic.ExplicitBounds.NSAux.EqInlSub

section

noncomputable section
namespace ExplicitBounds2.NSAux11

theorem zero_le_eqZero (k s j : ℕ) : 0 ≤ eqZeroOneDivMul k s j := by
  unfold eqZeroOneDivMul powAddDefEqZeroEq oneDivMul2
  split_ifs <;> positivity

private theorem eqZero_eq_one_div {k s j : ℕ} (hj : j ≠ 0) :
    eqZeroOneDivMul k s j = 1 / (4 * powAddDefEqZeroEq k) * (oneDivMul2 k / (k : ℝ) ^ 2) ^ (s - j) := by
  simp only [eqZeroOneDivMul, hj, ↓reduceIte]

theorem zero_le_oneDiv (k : ℕ) : 0 ≤ oneDivMul2 k := by
  unfold oneDivMul2; positivity

theorem zero_lt_oneDiv {k : ℕ} (hk : 1 ≤ k) : 0 < oneDivMul2 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold oneDivMul2; positivity

section Struct16
variable {ι κ φ : Type} {n s k : ℕ}

theorem absInr_le (hn : 0 < n) (l : Struct16 ι κ φ s) : absInrInl ι κ φ n s l ≤ n := by
  unfold absInrInl; split <;> omega

end Struct16

section Struct68
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem zero_lt_powAdd : 0 < powAddDefEqZeroEq k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold powAddDefEqZeroEq; positivity

theorem zero_lt_oneDiv_div :
    0 < oneDivMul2 k / (k : ℝ) ^ 2 ∧ oneDivMul2 k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hk)
  unfold oneDivMul2
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem zero_lt_eqZero_add (j : ℕ) : 0 < eqZeroOneDivMul k s (j + 1) := by
  have := zero_lt_powAdd hk
  have := (zero_lt_oneDiv_div hk).1
  rw [eqZero_eq_one_div j.succ_ne_zero]
  positivity

theorem mul_eqZero_le_eqZero_add_one {j : ℕ} (hj : j < s) : 12 * eqZeroOneDivMul k s j ≤ eqZeroOneDivMul k s (j + 1) := by
  rcases j with _ | j
  · simpa [eqZeroOneDivMul] using (zero_lt_eqZero_add (s := s) hk 0).le
  have e : eqZeroOneDivMul k s (j + 1) =
      eqZeroOneDivMul k s (j + 1 + 1) * (oneDivMul2 k / (k : ℝ) ^ 2) := by
    rw [eqZero_eq_one_div j.succ_ne_zero, eqZero_eq_one_div (j + 1).succ_ne_zero,
      show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
  have := mul_le_mul_of_nonneg_left (zero_lt_oneDiv_div hk).2
    (zero_lt_eqZero_add (s := s) hk (j + 1)).le
  linarith

theorem sum_mem_range_eqZero {j : ℕ} (hj : j ≤ s) :
    ∑ i ∈ Finset.range j, eqZeroOneDivMul k s (i + 1) ≤ 2 * eqZeroOneDivMul k s j := by
  induction j with
  | zero => simp [eqZeroOneDivMul]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (by omega), mul_eqZero_le_eqZero_add_one hk (show j < s by omega), zero_le_eqZero k s j]

theorem powAdd_mul_eqZero_le (j : ℕ) : powAddDefEqZeroEq k * eqZeroOneDivMul k s j ≤ 1 / 4 := by
  have hq := zero_lt_powAdd hk
  obtain ⟨h0, h12⟩ := zero_lt_oneDiv_div hk
  rw [eqZeroOneDivMul]
  split_ifs
  · norm_num
  · have h1 : (oneDivMul2 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ h0.le (by linarith)
    have e : powAddDefEqZeroEq k / (4 * powAddDefEqZeroEq k) = 1 / 4 := by field_simp
    rw [← mul_assoc, mul_one_div, e]
    linarith

theorem eqZero_eq_one_div_mul_mul : eqZeroOneMul k s = eqZeroOneDivMul k s 1 * (oneDivMul2 k / (k : ℝ) ^ 2) / 20 := by
  rw [eqZeroOneMul]; ring

theorem zero_lt_eqZero2 : 0 < eqZeroOneMul k s := by
  have := zero_lt_eqZero_add (s := s) hk 0
  have := (zero_lt_oneDiv_div hk).1
  rw [eqZero_eq_one_div_mul_mul hk]; positivity

theorem mul_eqZero_le_eqZero {j : ℕ} (hj : j < s) :
    240 * eqZeroOneMul k s ≤ eqZeroOneDivMul k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (zero_lt_oneDiv_div hk).2
      (zero_lt_eqZero_add (s := s) hk 0).le
    rw [eqZero_eq_one_div_mul_mul hk]
    linarith
  | succ j ih =>
    linarith [ih (by omega), mul_eqZero_le_eqZero_add_one hk hj, zero_lt_eqZero_add (s := s) hk j]

omit hk in
theorem eqZero_eq_eqZero_add {j : ℕ} (hj : j < s) :
    eqZeroAddPowAdd k s j = eqZeroAddPowAdd k s (j + 1) + powAddDefEqZeroEq k * eqZeroOneDivMul k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [eqZeroAddPowAdd, eqZeroAddPowAdd, e, Finset.sum_insert (by simp)]
  ring

theorem eqZero_le_eqZero {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : eqZeroAddPowAdd k s j ≤ eqZeroAddPowAdd k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := eqZero_eq_eqZero_add (k := k) (show j < s by omega)
    have := mul_pos (zero_lt_powAdd hk) (zero_lt_eqZero_add (s := s) hk j)
    linarith [ih (by omega)]

theorem eqZero_le_div (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : eqZeroAddPowAdd k s j ≤ 2 / 3 := by
  refine (eqZero_le_eqZero hk j.zero_le hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, eqZeroOneDivMul k s i =
      ∑ i ∈ Finset.range s, eqZeroOneDivMul k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (eqZeroOneDivMul k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (sum_mem_range_eqZero (s := s) hk le_rfl) (zero_lt_powAdd hk).le
  have h5 : 1 ≤ powAddDefEqZeroEq k := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold powAddDefEqZeroEq; nlinarith
  have x2 := le_mul_of_one_le_left (zero_lt_eqZero_add (s := s) hk 0).le h5
  rw [eqZeroAddPowAdd, e]
  linarith [powAdd_mul_eqZero_le (s := s) hk s, powAdd_mul_eqZero_le (s := s) hk 1,
    mul_eqZero_le_eqZero hk hs]

theorem oneAdd_add_mul_eqZero {i j : ℕ} (h : i < j) (hj : j ≤ s) :
    oneAddMulSubMul k s j + 2 * eqZeroOneMul k s ≤ oneAddMulSubMul k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by
    exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (zero_lt_eqZero2 (s := s) hk).le
  unfold oneAddMulSubMul
  linarith

end Struct68

end ExplicitBounds2.NSAux11
