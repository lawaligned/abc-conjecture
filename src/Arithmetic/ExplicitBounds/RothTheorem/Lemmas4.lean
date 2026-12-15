import Arithmetic.Roth.MulLogAdd

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2 MvPolynomial

theorem zero_le_mul_one_add_mul_add {n d k K h e t₀ : ℕ} {κ mulAddPowMulMulLogSub ly J lam s : ℝ} (hG : OneLeAnd n d k K
    h e t₀ κ) (hlH : 0 < mulAddPowMulMulLogSub)
    (h6 : mulAddPowMulMulLogSub ≤ ly) (tendstoAtTop : J = 4 * ((d : ℝ) + 2) * mulAddPowMulMulLogSub) (isHomogeneousSubOne2 : lam = mulAddPowMulMulLogSub / J) (hs : s = 1 / ((K : ℝ) +
        e)) :
    0 ≤ lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) ∧
      lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) + 1 / k ≤ K * (ly / J) := by
  obtain ⟨-, -, h8, -, -, -, -, -, -, x2, x3⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h9 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast h8
  have h10 : 0 < J := by rw [tendstoAtTop]; positivity
  have h11 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [isHomogeneousSubOne2, tendstoAtTop]; field_simp
  have h14 : 0 ≤ lam := by rw [h11]; positivity
  have hsK : (1 + s) * ((K : ℝ) + e) = K + e + 1 := by
    rw [hs]; field_simp
  rw [hsK]
  refine ⟨mul_nonneg h14 (by linarith), ?_⟩
  have h1 : (K : ℝ) * lam ≤ K * (ly / J) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    rw [isHomogeneousSubOne2]; exact div_le_div_of_nonneg_right h6 h10.le
  have h2 : 1 / (k : ℝ) ≤ lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by
    have h3 : 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1) - e - 1 := by linarith
    calc 1 / (k : ℝ) = 1 / (4 * ((d : ℝ) + 2)) * (4 * ((d : ℝ) + 2) / k) := by
          field_simp
      _ ≤ _ := by rw [h11]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : lam * ((K : ℝ) + e + 1 - κ * ((t₀ : ℝ) - 1)) =
      K * lam - lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by ring
  rw [h4]
  linarith

theorem zero_le_mul_one {n d k K h e t₀ : ℕ} {κ mulAddPowMulMulLogSub lx ly J lam s : ℝ} (hG : OneLeAnd n d k
    K h e t₀ κ) (hlH : 0 < mulAddPowMulMulLogSub)
    (h15 : mulAddPowMulMulLogSub ≤ lx) (h6 : mulAddPowMulMulLogSub ≤ ly) (tendstoAtTop : J = 4 * ((d : ℝ) + 2) * mulAddPowMulMulLogSub) (isHomogeneousSubOne2 : lam = mulAddPowMulMulLogSub / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧ lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h
        : ℕ) * (ly / J) := by
  obtain ⟨-, hh, h8, -, -, -, -, hdk, -, -, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h9 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast h8
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h16 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have h10 : 0 < J := by rw [tendstoAtTop]; positivity
  have h11 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [isHomogeneousSubOne2, tendstoAtTop]; field_simp
  have h14 : 0 ≤ lam := by rw [h11]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h17 : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) h9
  refine ⟨mul_nonneg h14 (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [isHomogeneousSubOne2]; exact div_le_div_of_nonneg_right h15 h10.le
  have hy : lam ≤ ly / J := by rw [isHomogeneousSubOne2]; exact div_le_div_of_nonneg_right h6 h10.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx
      (Nat.cast_nonneg _)
  have h18 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy
      (Nat.cast_nonneg _)
  have h19 : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left h17 (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) h16
      _ = 1 * lam := by rw [h11, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' h14
  push_cast at hx3 h18 ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end ExplicitBounds2.RothTheorem2
