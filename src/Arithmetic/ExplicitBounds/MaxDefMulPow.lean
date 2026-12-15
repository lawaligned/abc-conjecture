import Arithmetic.ExplicitBounds.ScaleStructLogLe.IccPowMul
import Arithmetic.ExplicitBounds.OneLeLog

namespace ExplicitBounds2

def maxDefMulPow (M n : ℕ) : ℕ := max (max n 10) M

def mulPowAddDefEq (M n : ℕ) : ℕ := 17 * 1755 ^ n + maxDefMulPow M n + 5

def mulPowDefEqMax (n : ℕ) : ℕ := 1729 * 2 ^ n

def maxMulPowMul (M n : ℕ) : ℕ :=
  max (mulPowAddDefEq M n * mulPowDefEqMax n) (10 * ((n + 4) * 10 + 21))

def addMulMulPow (M n : ℕ) : ℕ :=
  maxMulPowMul M n + 10 * (mulPowAddDefEq M n + 30) +
    mulPowAddDefEq M n * mulPowDefEqMax n

def powAddPowMulMaxDef (M n : ℕ) : ℕ :=
  addMulMulPow M n ^ 2 + 10 ^ 6 * (maxDefMulPow M n + 1) ^ 3 + maxMulPowMul M n +
    11 * n + 20 + 10 ^ 30

def powTheoremLe (M n : ℕ) : ℕ := 3 ^ powAddPowMulMaxDef M n

theorem logLe_mulPow_maxMul_log (M n : ℕ) (J : ℝ) (tendstoAtTop : (powTheoremLe M n : ℝ) ≤ J) :
    powDefPrincipalAbs ≤ Real.log J ∧ 10 ^ 6 * ((maxDefMulPow M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧
    Real.log J ^ (mulPowAddDefEq M n * mulPowDefEqMax n) ≤ J ∧
    ∀ c₀ : ℝ, c₀ ≤ M →
      LogLeAnd n (mulPowAddDefEq M n) (maxMulPowMul M n) c₀ J (Real.log J) := by
  set t := Real.log J
  have h6 : (3 : ℝ) ^ powAddPowMulMaxDef M n ≤ J := by
    rw [powTheoremLe, Nat.cast_pow, Nat.cast_ofNat] at tendstoAtTop
    exact tendstoAtTop
  have hJ₀ : 0 < J := lt_of_lt_of_le (by positivity) h6
  have hR : (powAddPowMulMaxDef M n : ℝ) ≤ t := by
    have h := Real.log_le_log (by positivity) h6
    rw [Real.log_pow] at h
    nlinarith [one_le_log, (powAddPowMulMaxDef M n).cast_nonneg (α := ℝ)]
  simp only [powAddPowMulMaxDef, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] at hR
  have hn := n.cast_nonneg (α := ℝ)
  have hC := (maxMulPowMul M n).cast_nonneg (α := ℝ)
  have hK : (0 : ℝ) ≤ (addMulMulPow M n : ℝ) ^ 2 := by positivity
  have hm : (maxDefMulPow M n : ℝ) + 1 ≤ (maxDefMulPow M n + 1) ^ 3 :=
    le_self_pow₀ (by linarith [(maxDefMulPow M n).cast_nonneg (α := ℝ)]) (by norm_num)
  have ht : (10 : ℝ) ^ 30 ≤ t := by linarith
  have h8 : ∀ a ≤ addMulMulPow M n, t ^ a ≤ J := fun a ha =>
    (pow_le_pow_right₀ (by linarith) ha).trans <|
      (pow_le_exp2 t _ (by linarith)).trans_eq (Real.exp_log hJ₀)
  have hsum : addMulMulPow M n = maxMulPowMul M n +
      10 * (mulPowAddDefEq M n + 30) + mulPowAddDefEq M n * mulPowDefEqMax n := rfl
  refine ⟨ht, by linarith, h8 _ (by omega), fun c₀ hc₀ => ?_⟩
  have h9 : (20 : ℝ) ≤ J := by
    have h := Real.add_one_le_exp t
    rw [Real.exp_log hJ₀] at h
    linarith
  have hb : 20 ≤ mulPowAddDefEq M n := by
    have : 10 ≤ maxDefMulPow M n := le_trans (le_max_right n 10) (le_max_left _ _)
    have : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    unfold mulPowAddDefEq
    omega
  have hM : (M : ℝ) ≤ maxDefMulPow M n := by exact_mod_cast le_max_right _ _
  have ht₂ : t ≤ t ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  exact ⟨le_rfl, h9, hb, ⟨by linarith, by linarith, by linarith⟩, h8 _ (by omega),
    h8 _ (by omega)⟩

end ExplicitBounds2
