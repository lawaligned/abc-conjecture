import Arithmetic.Assembly.Bounds

namespace Arithmetic2.Assembly
open E Lifting

theorem liftExp_mul_le_pow {n : ℕ} (hn : 0 < n) : liftExp n * 530 ≤ 2 ^ 21 * n := by
  unfold liftExp ExplicitBounds2.maxDefMulPow
  omega

theorem zeroLt31 : ZeroLtImpOneLe := by
  intro n Q J hn hQ tendstoAtTop
  have h6 := liftExp_mul_le_pow hn
  have hK0 : 0 < liftExp n * 530 := by unfold liftExp; omega
  generalize liftExp n * 530 = K at tendstoAtTop h6 hK0 ⊢
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have h8 : (K : ℝ) ≤ 2 ^ 21 * n := by exact_mod_cast h6
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have three : Real.exp (100 * n ^ 2) ≤ 3 ^ (100 * n ^ 2) := by
    have e : Real.exp (100 * n ^ 2) = Real.exp 1 ^ (100 * n ^ 2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have p1 : (1 : ℝ) ≤ 3 ^ (100 * n ^ 2) := one_le_pow₀ (by norm_num)
  have h9 : 0 < Q * 3 ^ (100 * n ^ 2) := by positivity
  have h10 : 0 < J := (pow_pos h9 _).trans_le tendstoAtTop
  obtain ⟨y, hy⟩ : ∃ y, Real.log J = K * y := ⟨Real.log J / K, by field_simp⟩
  have hB : Q * 3 ^ (100 * n ^ 2) ≤ Real.exp y := by
    rw [← Real.exp_log h9, Real.exp_le_exp]
    have := Real.log_le_log (pow_pos h9 _) tendstoAtTop
    rw [Real.log_pow, hy] at this
    exact le_of_mul_le_mul_left this (by linarith)
  have h11 : 100 * (n : ℝ) ^ 2 ≤ y := Real.exp_le_exp.1 (three.trans (le_trans (by nlinarith) hB))
  refine ⟨Real.exp y, le_trans (by nlinarith) hB, by rw [← Real.exp_nat_mul, ← hy, Real.exp_log h10], ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, y = 4 * n * x := ⟨y / (4 * n), by field_simp⟩
  have h14 : 25 * (n : ℝ) ≤ x := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (n : ℝ) by linarith)
    nlinarith
  have x0 : 25 ≤ x := by linarith
  have taylor : x ^ 12 / (12 : ℕ).factorial ≤ Real.exp x := Real.pow_div_factorial_le_exp x (by linarith) 12
  have fact : ((12 : ℕ).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  have nine : (25 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) x0 9
  have eqGt23 : 625 * ((n : ℝ) * n * x) ≤ x ^ 3 := by
    have : 25 * (n : ℝ) * (25 * n) ≤ x * x := mul_le_mul h14 h14 (by linarith) (by linarith)
    nlinarith
  have nn : 25 ≤ (n : ℝ) * n * x := by nlinarith
  have small : 7000 * x ^ 3 ≤ Real.exp x := by
    refine le_trans ?_ taylor
    rw [fact, le_div_iff₀ (by norm_num), show x ^ 12 = x ^ 9 * x ^ 3 by ring]
    have : 0 ≤ x ^ 3 := by positivity
    nlinarith
  have add_one_of_exists : 5 ≤ Real.exp (x / 2) := le_trans (by linarith) (Real.add_one_le_exp _)
  have base : 2 * Real.log J + 4 ≤ Real.exp (x / 2) * Real.exp x := by
    have h₁ : (K : ℝ) * y ≤ 2 ^ 21 * n * (4 * n * x) := by
      rw [hx]; exact mul_le_mul_of_nonneg_right h8 (by positivity)
    have h₂ : 5 * Real.exp x ≤ Real.exp (x / 2) * Real.exp x := mul_le_mul_of_nonneg_right add_one_of_exists (Real.exp_pos _).le
    rw [hy]
    nlinarith
  have relAlgDef : 0 ≤ 2 * Real.log J + 4 := by
    have : 0 ≤ (K : ℝ) * y := by rw [hx]; positivity
    rw [hy]; linarith
  have root : √(Real.exp y) = Real.exp (n * (x / 2)) * (Real.exp (x / 2) * Real.exp x) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_half, hx]
    congr 1
    ring
  rw [root]
  refine mul_le_mul (add_one_of_exists.trans (Real.exp_le_exp.2 (by nlinarith))) (pow_le_pow_left₀ relAlgDef base n) (pow_nonneg relAlgDef n)
    (Real.exp_pos _).le

theorem pow_mul_add_le (j : ℕ) : j ^ 2 * (j + 300) ≤ 2 ^ (15 + 3 * (j / 11)) := by
  have key : ∀ q : ℕ, (11 * q + 10) ^ 2 * (11 * q + 310) ≤ 2 ^ (15 + 3 * q) := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [show 15 + 3 * (q + 1) = 15 + 3 * q + 3 by ring, pow_add]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (key (j / 11))

theorem threshold_le_tower : SizeBoundImpSizeBound := by
  intro size height j hj
  have h6 : 6 ≤ AbcSetup.logDepth j := by unfold AbcSetup.logDepth; omega
  have h8 : 64 ≤ AbcSetup.depth j := (Nat.pow_le_pow_right (by norm_num) h6 : 2 ^ 6 ≤ 2 ^ AbcSetup.logDepth j)
  have eqGt23 : (AbcSetup.depth j + 1) ^ 3 ≤ 2 * 2 ^ (3 * AbcSetup.logDepth j) := by
    rw [mul_comm 3, pow_mul]
    change _ ≤ 2 * AbcSetup.depth j ^ 3
    generalize AbcSetup.depth j = D at h8
    nlinarith [Nat.mul_le_mul_right (D * D) h8, Nat.mul_le_mul_right D h8]
  have H := height size liftBound (2 ^ 26 * (AbcSetup.depth j + 1)) j hj (by omega) fun m hm => by
    generalize AbcSetup.depth j = D at h8 hm
    have sq : 1400 ≤ (D + 1) ^ 2 := by nlinarith
    have h₁ : 100 ^ 200 ≤ m :=
      calc 100 ^ 200 ≤ (2 ^ 7) ^ 200 := Nat.pow_le_pow_left (by norm_num) 200
        _ = 2 ^ (7 * 200) := (pow_mul _ _ _).symm
        _ ≤ m := (Nat.pow_le_pow_right (by norm_num) sq).trans hm
    have h₂ : 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 200 :=
      calc 3 ^ (100 * (D + 1) ^ 2) ≤ (2 ^ 2) ^ (100 * (D + 1) ^ 2) := Nat.pow_le_pow_left (by norm_num) _
        _ = (2 ^ (D + 1) ^ 2) ^ 200 := by
          rw [← pow_mul, ← pow_mul, show 2 * (100 * (D + 1) ^ 2) = (D + 1) ^ 2 * 200 by ring]
        _ ≤ m ^ 200 := Nat.pow_le_pow_left hm 200
    have h₃ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 801 := by
      rw [mul_pow, ← pow_mul, show 801 = 1 + 3 * 200 + 200 from rfl, pow_add, pow_add, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
    have m1 : 0 < m := lt_of_lt_of_le (by positivity) hm
    refine (Nat.pow_le_pow_left h₃ _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right m1 ?_
    unfold liftExp ExplicitBounds2.maxDefMulPow
    omega
  refine H.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc 2 ^ 28 * j ^ 2 * (j + 300) * (AbcSetup.depth j + 1) ^ 2 * (2 ^ 26 * (AbcSetup.depth j + 1))
      = 2 ^ 54 * (j ^ 2 * (j + 300)) * (AbcSetup.depth j + 1) ^ 3 := by ring
    _ ≤ 2 ^ 54 * 2 ^ (15 + 3 * (j / 11)) * (2 * 2 ^ (3 * AbcSetup.logDepth j)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (pow_mul_add_le j)) eqGt23
    _ = 2 ^ (54 + (15 + 3 * (j / 11)) + (1 + 3 * AbcSetup.logDepth j)) := by
        rw [pow_add 2 (54 + _), pow_add 2 54, pow_add 2 1, pow_one]
    _ ≤ 2 ^ (12 * j + 65) := Nat.pow_le_pow_right (by norm_num) (by unfold AbcSetup.logDepth; omega)

end Arithmetic2.Assembly
