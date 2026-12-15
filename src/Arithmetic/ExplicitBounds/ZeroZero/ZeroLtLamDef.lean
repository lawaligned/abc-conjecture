import Arithmetic.ExplicitBounds.ZeroZero.LamDefEq

noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib

namespace LevelDefImp
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (K : LevelDefImp d n)

theorem eq_lamDef_div_pow (i : ℕ) : K.fn171 i = K.lamDefEq / (K.Q : ℝ) ^ i := rfl

theorem zero_eq_lamDef : K.fn171 0 = K.lamDefEq := by
  rw [eq_lamDef_div_pow, pow_zero, div_one]

theorem mul_eq_add_mul_lamDef (i j : ℕ) :
    K.fn171 i * K.fn171 j = K.fn171 (i + j) * K.lamDefEq := by
  simp only [eq_lamDef_div_pow, pow_add]
  ring

theorem divPow_mul_eq_add (i : ℕ) :
    K.divPowDef * K.fn171 i = K.fn171 (i + 13) * K.J := by
  simp only [eq_lamDef_div_pow, divPowDef, pow_add]
  ring

end LevelDefImp

namespace LevelDefImp.LeZeroLt
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {K : LevelDefImp d n} (h : K.LeZeroLt)
include h

theorem le197 : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.le7
theorem one_le21 : (1 : ℝ) ≤ K.Q := by linarith [h.le197]
theorem zero_lt26 : (0 : ℝ) < K.Q := by linarith [h.le197]
theorem le191 : (n : ℝ) ≤ K.Q := by exact_mod_cast h.le19
theorem zero_lt_pow3 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.zero_lt26 i
theorem one_le_pow2 (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.one_le21
theorem pow_le_pow2 {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.one_le21 hij
theorem mul_pow_le_pow2 {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.le197 (h.zero_lt_pow3 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.pow_le_pow2 hij
theorem mul_pow_le_pow3 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.mul_pow_le_pow2 hij
theorem one_le_pow4 (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.one_le_pow2 i
theorem one_le11 : 1 ≤ K.J := (h.one_le_pow2 60).trans h.le9
theorem zero_lt24 : 0 < K.J := one_pos.trans_le h.one_le11
theorem one_le_lamDef : 1 ≤ K.lamDefEq := (h.one_le_pow2 60).trans h.powLeLamDef
theorem zero_lt_lamDef : 0 < K.lamDefEq := one_pos.trans_le h.one_le_lamDef
theorem mul_div_pow_le {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) :
    100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.zero_lt_pow3 j) (h.zero_lt_pow3 i), mul_right_comm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.mul_pow_le_pow2 hij) hx |>.trans_eq' (by ring)
theorem pow_mul_div_pow (x : ℝ) {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have := (h.zero_lt_pow3 a).ne'
  have := (h.zero_lt_pow3 i).ne'
  rw [e, pow_add]
  field_simp
theorem zero_lt27 (i : ℕ) : 0 < K.fn171 i := div_pos h.zero_lt_lamDef (h.zero_lt_pow3 i)
theorem le256 {i j : ℕ} (hij : i ≤ j) : K.fn171 j ≤ K.fn171 i :=
  div_le_div_of_nonneg_left h.zero_lt_lamDef.le (h.zero_lt_pow3 i) (h.pow_le_pow2 hij)
theorem mul_le17 {i j : ℕ} (hij : i < j) :
    100 * K.fn171 j ≤ K.fn171 i :=
  h.mul_div_pow_le h.zero_lt_lamDef.le hij
theorem pow_mul_eq {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * K.fn171 j = K.fn171 i :=
  h.pow_mul_div_pow _ e
theorem mul_add_one_eq (i : ℕ) : K.Q * K.fn171 (i + 1) = K.fn171 i := by
  simpa using h.pow_mul_eq (a := 1) (i := i) rfl
theorem one_le25 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.fn171 i :=
  ((one_le_div (h.zero_lt_pow3 60)).2 h.powLeLamDef).trans (h.le256 hi)
theorem zero_lt_divPow : 0 < K.divPowDef := div_pos h.zero_lt24 (h.zero_lt_pow3 13)
theorem pow_mul_divPow_eq : (K.Q : ℝ) ^ 13 * K.divPowDef = K.J :=
  mul_div_cancel₀ _ (h.zero_lt_pow3 13).ne'
theorem sqrtMul_le_one : K.level.sqrtMulField ≤ 1 :=
  h.trace.1.trans ((div_le_one (h.zero_lt_pow3 60)).2 (h.one_le_pow2 60))
theorem le_one17 : K.level.η ≤ 1 :=
  h.trace.2.trans ((div_le_one (h.zero_lt_pow3 60)).2 (h.one_le_pow2 60))
theorem zero_lt17 : 0 < K.D₀ := h.zero_lt24.trans_le h.low.2.2.1
theorem zero_le40 : 0 ≤ K.μ := h.zeroLeMulThreshold.1.trans h.zeroLeMulThreshold.2.1
theorem pow_mul_le : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.zero_lt_pow3 20).le).trans h.zeroLeMulThreshold.2.2).trans
    (mul_le_of_le_one_left h.zero_le40 h.le_one17)
theorem one_le20 : 1 ≤ K.μ :=
  (one_le_mul_of_one_le_of_one_le (h.one_le_pow2 20) h.one_le11).trans h.pow_mul_le
theorem lt_card {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.level.fn268.card :=
  hx.trans_lt h.le_mul_pow_mul_and
theorem one_le17 : 1 ≤ K.ρ := by exact_mod_cast h.one_le_lamDef.trans h.low.2.2.2
theorem sqrtDef_pow_eq : K.sqrtDefEq ^ 2 = K.level.κ' :=
  Real.sq_sqrt (K.level.zeroLe5.trans h.powDivLeAnd.2.1)
theorem div_mul_lamDef_le :
    57 / 100 * K.lamDefEq ≤ K.sqrtDefEq ∧ K.sqrtDefEq ≤ 64 / 100 * K.lamDefEq := by
  have := h.zero_lt_lamDef
  obtain ⟨h₁, h₂, h₃⟩ := h.powDivLeAnd
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem zero_lt_sqrtDef : 0 < K.sqrtDefEq :=
  lt_of_lt_of_le (by linarith [h.zero_lt_lamDef]) h.div_mul_lamDef_le.1
theorem mul_le_div_mul_lamDef_pow : n * K.level.κ ≤ 2 / 5 * K.Q * K.lamDefEq ^ 2 :=
  calc n * K.level.κ ≤ K.Q * (2 / 5 * K.lamDefEq ^ 2) :=
        mul_le_mul h.le191 (h.powDivLeAnd.2.1.trans h.powDivLeAnd.2.2) K.level.zeroLe5 h.zero_lt26.le
    _ = _ := by ring
theorem le_and_le_mul :
    K.fn171 4 ≤ (⌈K.fn171 4⌉₊ : ℝ) ∧ (⌈K.fn171 4⌉₊ : ℝ) ≤ 2 * K.fn171 4 ∧
      0 < ⌈K.fn171 4⌉₊ ∧ ⌈K.fn171 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.zero_lt27 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.zero_lt27 4).le, h.one_le25 (i := 4) (by norm_num)]
  · exact ((h.le256 (Nat.zero_le 4)).trans_eq K.zero_eq_lamDef).trans h.low.2.2.2

end LevelDefImp.LeZeroLt

end ExplicitBounds2.ZeroZero2
