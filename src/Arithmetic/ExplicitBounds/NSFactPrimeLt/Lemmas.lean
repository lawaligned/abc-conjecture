import Arithmetic.ExplicitBounds.NSAux.PointBounds

namespace ExplicitBounds2.NSFactPrimeLt
open Arithmetic2 Arithmetic2.ConstantTuple NSAux11
open CoreLib CoreLib.JetTheory.Jet

theorem eqZero_eq_one_div_mul_mul (k s : ℕ) (hk : 1 ≤ k) :
    eqZeroOneMul k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have h6 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : oneDivMul2 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold oneDivMul2; field_simp
  unfold eqZeroOneMul eqZeroOneDivMul powAddDefEqZeroEq
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold oneDivMul2
  push_cast
  field_simp
  ring

theorem le_mul_pow_mul (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem divEq_eq_mul_pow (k s : ℕ) (hk : 1 ≤ k) :
    divEqZeroDef k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold divEqZeroDef
  rw [eqZero_eq_one_div_mul_mul k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem zero_lt_eqZero (k s : ℕ) (hk : 1 ≤ k) : 0 < eqZeroOneMul k s := by
  have hX2 := le_mul_pow_mul k s hk
  have h6 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [eqZero_eq_one_div_mul_mul k s hk]
  exact one_div_pos.mpr h6

section powers
variable {a k s : ℕ}

theorem mul_pow_add_mul_pow_add_le (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 + (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) :=
      by ring
  omega

theorem mul_pow_mul_pow_add_mul_pow (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := mul_pow_add_mul_pow_add_le k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans
      (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem powDiv_le_mul_add (hk : 1 ≤ k) (hs : s ≤ a) : powDivMul k s s ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) +
    (4 * a + 11)) := by
  have h6 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * oneDivMul2 k) = 4 * (k : ℝ) ^ 4 := by
    unfold oneDivMul2; field_simp; ring
  have hc : eqZeroOneDivMul k s 1 * oneDivMul2 k = 20 * (k : ℝ) ^ 2 * eqZeroOneMul k s := by
    unfold eqZeroOneMul; field_simp
  have q := mul_pow_add_mul_pow_add_le k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left
          (by omega) _).trans (Nat.pow_le_pow_right
          (by positivity) (by omega))) (mul_pow_mul_pow_add_mul_pow hk hs)
  unfold powDivMul
  rw [he, hc, eqZero_eq_one_div_mul_mul k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end ExplicitBounds2.NSFactPrimeLt
