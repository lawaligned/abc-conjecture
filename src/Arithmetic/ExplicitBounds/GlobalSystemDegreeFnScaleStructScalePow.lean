import Arithmetic.ExplicitBounds.ScaleStructLogLe.IccPowMul

noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21

def GlobalSystemDegreeFnScaleStructScalePow : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : ScaleStructLogLe d n),
  ((fn289 W.field56 W.scale : ℕ) : ℝ) ^ 2 / 3 ≤ pow2 W.scale W.fieldOneDiv ∧
  pow2 W.scale W.fieldOneDiv ≤ JetTheory.sumMemUpperEndPowSub (invPow W.scale) W.fieldOneDiv ∧
  JetTheory.sumMemUpperEndPowSub (invPow W.scale) W.fieldOneDiv ≤ (1 + 3 / W.logScaleDef ^ 2) * pow2 W.scale W.fieldOneDiv ∧
  JetTheory.sumMemUpperEndPowSub (invPow W.scale) W.fieldOneDiv ≤
    2 / 5 * ((fn289 W.field56 W.scale : ℕ) : ℝ) ^ 2

private theorem one_add_pow_mul2 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1 / 400) :
    (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  nlinarith [mul_nonneg h₀ h₀, mul_nonneg (mul_nonneg h₀ h₀) h₀]

theorem globalSystem45 : GlobalSystemDegreeFnScaleStructScalePow := by
  intro A d n W
  have ht : (20 : ℝ) ≤ W.logScaleDef := by
    have := W.field167.leAndMul.2.1
    exact le_of_add_le_of_nonneg_right this (by positivity)
  have hb : W.field56 ≠ 0 := by have := W.field167.le16; omega
  set t := W.logScaleDef
  set L := t ^ W.field56
  set η := invPow W.scale
  set lam := ((fn289 W.field56 W.scale : ℕ) : ℝ)
  have hη : η = (t ^ 2)⁻¹ := inv_pow _ _
  have h6 : 0 < η := by rw [hη]; positivity
  have hη₁ : η ≤ 1 / 400 := by
    rw [hη, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hL : 20 ≤ L := ht.trans (le_self_pow₀ (by linarith) hb)
  have hs := aux362 (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    h6 (by linarith) (by linarith)
  have hmem := div_le_and_upperEnd (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    h6 (by linarith) (by linarith)
  have hX := JetTheory.NSAddFintypeLam.sum_mem_pow_mul (Λ := W.fieldOneDiv) h6 (by linarith)
    fun l hl => by linarith [(hmem l hl).1]
  change |pow2 W.scale W.fieldOneDiv - _| ≤ _ at hs
  change pow2 W.scale W.fieldOneDiv ≤ _ ∧ _ ≤ (1 + η) ^ 2 * pow2 W.scale W.fieldOneDiv at hX
  set K := pow2 W.scale W.fieldOneDiv
  set X := JetTheory.sumMemUpperEndPowSub η W.fieldOneDiv
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have h8 : L ≤ lam := pow_le5
  have h9 : lam < L + 1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ L by linarith)
  have h10 : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hK : lam ^ 2 / 3 ≤ K := by nlinarith
  have hK₀ : 0 ≤ K := (by positivity : 0 ≤ lam ^ 2 / 3).trans hK
  have hsq : (1 + η) ^ 2 ≤ 1 + 3 / t ^ 2 := by rw [div_eq_mul_inv, ← hη]; nlinarith
  refine ⟨hK, hX.1, hX.2.trans (mul_le_mul_of_nonneg_right hsq hK₀), hX.2.trans ?_⟩
  have h11 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  calc (1 + η) ^ 2 * K ≤ (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h11 (sq_nonneg _)
    _ ≤ 2 / 5 * L ^ 2 :=
        mul_le_mul_of_nonneg_right (one_add_pow_mul2 h6.le hη₁) (sq_nonneg _)
    _ ≤ 2 / 5 * lam ^ 2 := by gcongr

end ExplicitBounds2
