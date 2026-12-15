import Arithmetic.ExplicitBounds.Abc.Basic2

namespace ExplicitBounds2.Abc.AbcReduction

private lemma exp_le_pow2 (B : ℕ) : Real.exp B ≤ (4 : ℝ) ^ B := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) B

private lemma pow_le_tower2_add (B x : ℕ) (hB : B ≤ AbcStatement2.tower2 2 x) :
    4 ^ B ≤ AbcStatement2.tower2 3 (x + 1) := by
  have hB' : B ≤ 2 ^ 2 ^ x := by simpa [AbcStatement2.tower2] using hB
  have h1 : 2 ≤ 2 ^ 2 ^ x :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have h2 : 2 ^ 2 ^ (x + 1) = 2 ^ 2 ^ x * 2 ^ 2 ^ x := by rw [pow_succ, pow_mul, sq]
  have hT : 2 * B ≤ 2 ^ 2 ^ (x + 1) := by rw [h2]; nlinarith
  simp only [AbcStatement2.tower2]
  calc 4 ^ B = 2 ^ (2 * B) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ 2 ^ 2 ^ (x + 1) := Nat.pow_le_pow_right (by norm_num) hT

theorem beyondToUniform : BeyondToUniform := by
  intro n B x hB x2 a b c ha hb hab hc
  set R : ℕ := AbcStatement2.naturalRadical2 (a * b * c) with hR
  set K : ℕ := AbcStatement2.tower2 3 (x + 1) with x3
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have h6 : 0 < R := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast h6
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have h8 : (1 : ℝ) ≤ (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
    Real.one_le_rpow hR1 (by linarith)
  have hK : (4 : ℝ) ^ B ≤ (K : ℝ) := by exact_mod_cast pow_le_tower2_add B x hB
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := (one_le_pow₀ (by norm_num)).trans hK
  have hc : (c : ℝ) ≤ (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) ∨ (c : ℝ) ≤ K := by
    rcases lt_or_ge (Real.log c) B with hlt | x4
    · right
      have h1 : (c : ℝ) < Real.exp B := (Real.log_lt_iff_lt_exp hc0).1 hlt
      linarith [exp_le_pow2 B]
    · left
      have h := x2 a b c ha hb hab hc x4
      push_cast at h
      have fn99 : (1 + 1 / ((n : ℝ) + 1)) * (1 - 1 / ((n : ℝ) + 2)) = 1 := by
        field_simp
        ring
      have h9 : Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log R :=
        calc Real.log c = (1 + 1 / ((n : ℝ) + 1)) * ((1 - 1 / ((n : ℝ) + 2)) * Real.log c) := by
              rw [← mul_assoc, fn99, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by linarith)
      rw [← Real.log_le_log_iff hc0 (by positivity), Real.log_rpow (by positivity)]
      exact h9
  rcases hc with hc | hc
  · calc (c : ℝ) ≤ 1 * (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by rw [one_mul]; exact hc
      _ ≤ _ := by gcongr
  · calc (c : ℝ) ≤ K * 1 := by rw [mul_one]; exact hc
      _ ≤ _ := by gcongr

end ExplicitBounds2.Abc.AbcReduction
