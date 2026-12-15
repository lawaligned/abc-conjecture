import Arithmetic.ExplicitBounds.NSMulDefLe.WeightVarTEqGtEq

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable {ι κ φ : Type} [Fintype φ] {n s k : ℕ}

private theorem mulAdd_mul_le_add {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(mulAddOneMulPow n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  refine Nat.ceil_le.2 ?_
  calc (mulAddOneMulPow n k : ℝ) * x ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * ((k : ℝ) ^ 2 / 4) := by
        unfold mulAddOneMulPow; push_cast; gcongr
    _ = ((n + 1) * k ^ 4 : ℕ) := by push_cast; ring

private theorem mulAdd_le_mulAdd_mul (hk : 1 ≤ k) (hnk : n ≤ k) {γ : ℕ → ℝ} {i : ℕ} (h6 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) :
    (mulAddMulAdd n k γ i : ℝ) ≤ mulAddOneMulPow n k * γ i + (n + 1) * k ∧
      mulAddMulAdd n k γ i ≤ 3 * k ^ 5 := by
  have hc := mulAdd_mul_le_add (n := n) hγ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · unfold mulAddMulAdd
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (mulAddOneMulPow n k : ℝ) * γ i)]
  · have h1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
      calc (n + 1) * k ^ 4 ≤ 2 * k * k ^ 4 := by gcongr; omega
        _ = 2 * k ^ 5 := by ring
    have h2 : n * k ≤ k ^ 5 := by
      calc n * k ≤ k ^ 2 := by rw [sq]; gcongr
        _ ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
    unfold mulAddMulAdd
    omega

theorem zero_le_and_mulDef (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) {n2 : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (tendstoAtTop : 0 < J) (hC : Arithmetic2.ConstantTuple.LogPlusLeMul s k n2 J z ρ u g τ γ) :
    (∀ l, 0 ≤ τ l ∧ (mulDefSupEq n k τ l : ℝ) ≤ mulAddOneMulPow n k * τ l + 1 ∧
      mulDefSupEq n k τ l ≤ (n + 1) * k ^ 2) ∧
    (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (mulAddOneMulPow n k : ℝ) * γ i + n
      * k ≤ mulAddMulAdd n k γ i ∧
      n * k + mulAddMulAdd n k γ i ≤ mulPow n k ∧
      oneDivMulAdd n k * mulAddMulAdd n k γ i ≤ addOneDiv k γ i) ∧
    4 * mulPow n k + 2 * k ≤ mulPowDef k := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : (mulAddOneMulPow n k : ℝ) = 4 * ((n : ℝ) + 1) * k ^ 2 := by
    unfold mulAddOneMulPow; push_cast; ring
  have hE : mulPow n k = 12 * ((n + 1) * k ^ 5) := by unfold mulPow mulAddOneMulPow; ring
  have h8 : k ≤ k ^ 5 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 5)
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨x2, hτ⟩ := hC.1 l
    have h9 : 0 ≤ Arithmetic2.logPlus (z l) := Real.log_nonneg (le_max_left _ _)
    have h10 : 0 ≤ τ l := by nlinarith
    refine ⟨h10, (Nat.ceil_lt_add_one (by positivity)).le, Nat.ceil_le.2 ?_⟩
    calc (mulAddOneMulPow n k : ℝ) * τ l ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * (1 / 4) := by
          rw [hr]; gcongr
      _ = ((n + 1) * k ^ 2 : ℕ) := by push_cast; ring
  · obtain ⟨hf, -, h6, hγ⟩ := hC.2.2 i hi
    have hsum : ∑ f, (g i f : ℝ) * (Arithmetic2.logPlus (eval z (u i f)) / J) ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
        by
      refine Finset.sum_le_sum fun f _ => ?_
      obtain ⟨-, hg, -, hl⟩ := hf f
      have h9 : 0 ≤ Arithmetic2.logPlus (eval z (u i f)) := Real.log_nonneg (le_max_left _ _)
      refine mul_le_mul (by exact_mod_cast hg) ?_ (by positivity) (by positivity)
      rw [div_le_iff₀ tendstoAtTop]
      linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have h11 : γ i ≤ (k : ℝ) ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right (show (Fintype.card φ : ℝ) ≤ k by exact_mod_cast hφ)
        (by positivity : (0 : ℝ) ≤ k * (1 / 4))
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      nlinarith
    obtain ⟨hD1, h14⟩ := mulAdd_le_mulAdd_mul hk hnk h6 h11
    refine ⟨h6, h11, ?_, ?_, ?_⟩
    · unfold mulAddMulAdd
      push_cast
      linarith [Nat.le_ceil ((mulAddOneMulPow n k : ℝ) * γ i)]
    · have hc := mulAdd_mul_le_add (n := n) h11
      have h4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
      have h1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 := by gcongr
      have h2 : n * k ≤ (n + 1) * k ^ 5 := by gcongr; omega
      rw [hE]
      unfold mulAddMulAdd
      omega
    · have h15 : (mulAddMulAdd n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by exact_mod_cast h14
      have hA : 1 / (mulAddOneMulPow n k : ℝ) * mulAddMulAdd n k γ i ≤ γ         i + 1 / (4 * k) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by rw [hr]; positivity)]
        calc (mulAddMulAdd n k γ i : ℝ) ≤ mulAddOneMulPow n k * γ i + (n         + 1) * k := hD1
          _ = (γ i + 1 / (4 * k)) * mulAddOneMulPow n k := by rw [hr]; field_simp
      have hB : oneDivMulPowDef k * mulAddMulAdd n k γ i ≤ 1 / (4 * k) :=        by
        calc oneDivMulPowDef k * mulAddMulAdd n k γ i ≤ 1 / (40 * (k : ℝ)        ^ 6) * (3 * k ^ 5) := by
              unfold oneDivMulPowDef; gcongr
          _ = 3 / 40 * (1 / k) := by field_simp
          _ ≤ 1 / (4 * k) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      unfold oneDivMulAdd addOneDiv
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by unfold mulDefMulDef; positivity),
        add_mul]
      have : 1 / (2 * (k : ℝ)) = 1 / (4 * k) + 1 / (4 * k) := by ring
      linarith
  · rw [hE]
    unfold mulPowDef
    have h1 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ 2 * k * k ^ 5 := by gcongr; omega
        _ = 2 * k ^ 6 := by ring
    have h2 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
    have h3 : k ≤ k ^ 8 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 8)
    omega

end ExplicitBounds2.NSMulDefLe
