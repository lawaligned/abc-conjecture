import Arithmetic.ExplicitBounds.RothTheorem.DefMapAlgebraFact

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2

private theorem mul_pow_le_mul_sub_pow {n : ℕ} {d κ : ℝ} (hd : 3 ≤ d) (h6 : 2 ≤ κ)
    (h8 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) : 2 * κ ^ 2 ≤ 3 * n * (κ - 2) ^ 2 := by
  have h9 : 0 < κ := by linarith
  have fn94 : 0 < κ ^ 2 := by positivity
  set a : ℝ := (κ - 2) ^ 2 / κ ^ 2 with h18
  have ha : 1 + -a = 4 * (κ - 1) / κ ^ 2 := by
    rw [h18]
    field_simp
    ring
  have h19 : a ≤ 1 := by
    rw [h18, div_le_one fn94]
    nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
  have h10 : (1 + -a) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [ha, div_pow, pow_mul]
  have hle : d * (1 + -a) ^ n ≤ 1 := by
    rw [h10, mul_div_assoc', div_le_one (by positivity)]
    exact h8
  have hna : 2 ≤ 3 * (n * a) := by
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ 1 - n * a := by linarith
    have e1 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ d by linarith)
    have e2 := mul_le_mul_of_nonneg_right hd h1
    linarith
  have h20 : n * a * κ ^ 2 = n * (κ - 2) ^ 2 := by
    rw [h18]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hna fn94.le]

private theorem mul_add_sub_mul {n : ℕ} {d κ e ν η : ℝ} (hn : 1 ≤ n) (hd : 3 ≤ d) (h6 : 2 ≤ κ)
    (h11 : κ < d) (h8 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) (he : 0 < e) (hν : 0 ≤ ν)
    (h18 : κ * ν ≤ (1 - η) * e) (h14 : κ * (η * e) = 8 * n * d ^ 2) :
    d * (e + (κ - 2) * ν + 2 * (2 + (κ - 2))) ^ (2 * n) < (1 + (κ - 2)) ^ n * e ^ (2 * n) := by
  have h9 : 0 < κ := by linarith
  have h15 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := mul_pow_le_mul_sub_pow hd h6 h8
  set lam : ℝ := κ - 2 with isHomogeneousSubOne2
  have h19 : 0 ≤ lam := by linarith
  have h20 : 0 < lam := by
    rcases h19.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq
      nlinarith
  have h16 : 2 * κ ^ 3 < 8 * n * lam * d ^ 2 := by
    have h1 : 2 * κ ^ 3 ≤ 3 * n * lam ^ 2 * κ := by nlinarith
    have hlk : lam * κ < d ^ 2 := by nlinarith
    have hnl : 0 < (n : ℝ) * lam := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlk hnl]
  have h22 : κ * (e + lam * ν + 2 * (2 + lam)) < 2 * (1 + lam) * e := by
    have h1 : κ * (lam * ν) ≤ lam * ((1 - η) * e) := by
      have := mul_le_mul_of_nonneg_left h18 h19
      linarith
    have h2 : κ * (2 * κ ^ 2) < κ * (lam * (η * e)) := by
      have : κ * (lam * (η * e)) = lam * (8 * n * d ^ 2) := by rw [← h14]; ring
      rw [this]
      nlinarith
    have h3 : 2 * κ ^ 2 < lam * (η * e) := lt_of_mul_lt_mul_left h2 h9.le
    have h4 : 2 + lam = κ := by rw [isHomogeneousSubOne2]; ring
    rw [h4]
    nlinarith
  have h24 : 0 ≤ κ * (e + lam * ν + 2 * (2 + lam)) := by positivity
  have h25 : (κ * (e + lam * ν + 2 * (2 + lam))) ^ 2 < (2 * (1 + lam) * e) ^ 2 :=
    pow_lt_pow_left₀ h22 h24 two_ne_zero
  have h10 : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n < ((2 * (1 + lam) * e) ^ 2) ^ n :=
    pow_lt_pow_left₀ h25 (by positivity) (by omega)
  have hL : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n =
      κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n) := by
    rw [← pow_mul, mul_pow]
  have hR : ((2 * (1 + lam) * e) ^ 2) ^ n = (4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n)) := by
    have : (2 * (1 + lam) * e) ^ 2 = (4 * (κ - 1)) * ((1 + lam) * e ^ 2) := by rw [isHomogeneousSubOne2]; ring
    rw [this, mul_pow, mul_pow (1 + lam), ← pow_mul]
  rw [hL, hR] at h10
  have h17 : 0 < d := by linarith
  have h26 : 0 < κ ^ (2 * n) := by positivity
  have hB : 0 ≤ (1 + lam) ^ n * e ^ (2 * n) := by positivity
  have h27 : κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) <
      κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := by
    calc κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n))
        = d * (κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) := by ring
      _ < d * ((4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n))) := mul_lt_mul_of_pos_left h10 h17
      _ = (d * (4 * (κ - 1)) ^ n) * ((1 + lam) ^ n * e ^ (2 * n)) := by ring
      _ ≤ κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := mul_le_mul_of_nonneg_right h8 hB
  exact lt_of_mul_lt_mul_left h27 h26.le

theorem leImp18 : LeImpLe4 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨h6, h8⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with h18
  set e : ℕ := mulPowMul2 n d t with he
  set K : ℕ := subOneMul n d t with hK
  set h : ℕ := addPowMulSub n d t with hh
  set k : ℕ := mulAddPowAdd n d t with hk
  have h19 : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have h20 : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have h22 : h = addPowMulAddDef (2 * (n - 1)) e + K + 4 * n := rfl
  have h24 : k = 6 * h + e + 8 * (d + 2) := rfl
  have h25 : 64 * d ^ 2 ≤ e := by
    rw [h19]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr <;> omega
  have h26 : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have h27 : 4 ≤ e := by omega
  have h16 : (2 * d) ^ 3 ≤ K := by
    have h28 : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ h28
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le h25)
      _ = K := h20.symm
  have h29 : 6 ≤ n * d := le_trans (by norm_num) (Nat.mul_le_mul hn hd)
  have h30 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h33 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have h34 : 0 < β := by rw [h18]; positivity
  have h15 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h17 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h35 : (6 : ℝ) ≤ n * d := by exact_mod_cast h29
  have h9 : 0 < κ := by linarith
  have h36 : κ + β ≤ d := by linarith
  have h37 : κ ≤ d := by linarith
  have h11 : κ < d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [h19]; push_cast; ring
  have h38 : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast h27
    linarith
  have h39 : β * e = 32 * n * d ^ 2 := by
    rw [heR, h18, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self h33.ne', mul_one]
  set η : ℝ := β / (4 * κ) with h40
  have h41 : 4 * κ * η = β := by
    rw [h40, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) h9).ne'
  have h42 : 0 < η := div_pos h34 (by linarith)
  have h43 : 8 * η ≤ 1 := by
    have h44 : β ≤ 1 := by
      have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
      rw [div_one] at this
      exact this
    linarith [mul_le_mul_of_nonneg_right h6 h42.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg h34.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * (e : ℝ) / κ with h45
  have h46 : κ * x = (1 - η) * (e : ℝ) := by
    rw [h45, mul_div_assoc']
    exact mul_div_cancel_left₀ _ h9.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) h38.le) h9.le
  have h47 : κ * ((e : ℝ) + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 16 * n * d) ≤ κ * (e : ℝ) + 16 * n * d ^ 2 := by
          have : κ * (16 * n * d) ≤ d * (16 * n * d) :=
            mul_le_mul_of_nonneg_right h37 (by positivity)
          nlinarith
      _ = κ * (e : ℝ) + β * e / 2 := by rw [h39]; ring
      _ = (κ + β / 2) * (e : ℝ) := by ring
      _ ≤ ((κ + β) * (1 - η)) * (e : ℝ) := mul_le_mul_of_nonneg_right hq h38.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * h46
  have h48 : (e : ℝ) + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left h47 h9
  have hdx : (e : ℝ) + 16 * n * d ≤ d * x :=
    le_trans h48 (mul_le_mul_of_nonneg_right h36 hx0)
  have h49 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set ν : ℕ := ⌊x⌋₊ with x2
  have h50 : (ν : ℝ) ≤ x := Nat.floor_le hx0
  have h51 : x < (ν : ℝ) + 1 := Nat.lt_floor_add_one x
  have h52 : 4 * n + 2 ≤ ν := by
    have : ((4 * n + 1 : ℕ) : ℝ) < ν := by push_cast; linarith
    have : 4 * n + 1 < ν := by exact_mod_cast this
    omega
  set t₀ : ℕ := ν + 1 - 4 * n with x3
  have h53 : t₀ + 4 * n = ν + 1 := by omega
  have h54 : (t₀ : ℝ) + 4 * n = ν + 1 := by exact_mod_cast h53
  have hκν : κ * ν ≤ κ * x := mul_le_mul_of_nonneg_left h50 h9.le
  have h55 : (2 : ℝ) * ν ≤ e := by
    linarith [mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν),
        mul_nonneg h42.le h38.le]
  have h56 : 2 * ν ≤ e := by exact_mod_cast h55
  have h57 : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d h57
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := h20.symm
  have h58 : (d : ℝ) * t₀ ≤ K := by exact_mod_cast hdt
  have h59 : (0 : ℝ) ≤ t₀ := Nat.cast_nonneg t₀
  have h60 : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have h61 : (0 : ℝ) < k := by linarith
  have h62 : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ h61]
    linarith
  have h14 : κ * (η * e) = 8 * n * d ^ 2 := by
    linear_combination ((e : ℝ) / 4) * h41 + (1 / 4 : ℝ) * h39
  have x4 := mul_add_sub_mul (n := n) (d := (d : ℝ)) (by omega) h17 h6 h11 h8 h38
    (Nat.cast_nonneg ν) (by linarith) h14
  refine ⟨K, h, e, t₀, ν, κ - 2, ?_, ?_, by omega, by linarith, x4⟩
  · unfold OneLeAnd
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by linarith, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_right h36 h59]
    · have h63 : (κ + β) * (x - 5 * n) ≤ (κ + β) * ((t₀ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left h36 (by positivity : (0 : ℝ) ≤ 5 * n)]
  · unfold OneLeAndAddMul
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end ExplicitBounds2.RothTheorem2
