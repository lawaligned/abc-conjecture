import Arithmetic.E.NSEq.PowLeImpGlobalSystemImpGlobalSystem

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSEq14.Struct35.NSGlobalSystem
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21

theorem one_add_pow_mul_div_add_mul {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have h6 : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem globalSystem23 : GlobalSystemDegreeFnStructPowDiv := by
  intro A d n W
  have hB := W.logLe
  have h6 : (20 : ℝ) ≤ W.t := by
    have h := hB.leAndMul.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < W.t := by linarith
  have mulPowLe2 : 1 ≤ W.b := by have := hB.le16; omega
  have hη : invPow W.t = (W.t ^ 2)⁻¹ := by
    show W.t⁻¹ ^ 2 = _
    rw [inv_pow]
  have h8 : 0 < invPow W.t := by rw [hη]; positivity
  have h9 : invPow W.t * W.t ^ 2 = 1 := by rw [hη]; field_simp
  have h10 : (400 : ℝ) ≤ W.t ^ 2 := by nlinarith
  have h11 : invPow W.t ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left h10 h8.le]
  have h14 : invPow W.t < 1 / 4 := by linarith
  have h15 : (20 : ℝ) ≤ W.t ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ W.t) mulPowLe2
    rw [pow_one] at this
    linarith
  have h16 : 0 < W.t ^ W.b := by linarith
  have hs := aux362 (θ := 1 / 2) (η := invPow W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    h8 h14 h16
  have hmem := div_le_and_upperEnd (θ := 1 / 2) (η := invPow W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    h8 h14 h16
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := JetTheory.NSAddFintypeLam.sum_mem_pow_mul h8 h14 hΛ
  have hk : pow2 W.t W.Λ = ∑ l ∈ field24 (1 / 2) (invPow W.t) (W.t ^ W.b),
      ModP.lo (invPow W.t) l ^ 2 * ModP.logRatio (invPow W.t) := rfl
  have h17 : JetTheory.sumMemUpperEndPowSub (invPow W.t) W.Λ = JetTheory.sumMemUpperEndPowSub (invPow W.t)
      (field24 (1 / 2) (invPow W.t) (W.t ^ W.b)) := rfl
  rw [← hk] at hs
  replace hX : pow2 W.t W.Λ ≤ JetTheory.sumMemUpperEndPowSub (invPow W.t) W.Λ ∧
      JetTheory.sumMemUpperEndPowSub (invPow W.t) W.Λ ≤ (1 + invPow W.t) ^ 2 * pow2 W.t W.Λ := hX
  have h18 : W.t ^ W.b ≤ ((fn289 W.b W.t : ℕ) : ℝ) := pow_le5
  have h19 : ((fn289 W.b W.t : ℕ) : ℝ) < W.t ^ W.b + 1 := Nat.ceil_lt_add_one h16.le
  set L := W.t ^ W.b with hL
  set K := pow2 W.t W.Λ with hK
  set X := JetTheory.sumMemUpperEndPowSub (invPow W.t) W.Λ with x2
  set η := invPow W.t with x3
  set lam := ((fn289 W.b W.t : ℕ) : ℝ) with isHomogeneousSubOne2
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have h20 : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have h22 : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have h24 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have h25 : 0 ≤ lam := by positivity
  have h26 : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have h27 : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / W.t ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right h27 K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left h24 (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (one_add_pow_mul_div_add_mul h8.le h11) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul h18 h18 h16.le h25
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end Arithmetic2.E.NSEq14.Struct35.NSGlobalSystem
