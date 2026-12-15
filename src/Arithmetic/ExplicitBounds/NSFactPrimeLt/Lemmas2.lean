import Arithmetic.ExplicitBounds.NSFactPrimeLt.FinEqTrueImpZero

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

variable [Pred13]

theorem le_and_div_le {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : LePosZero ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ Pred13.sz k ∧ 2 / (Pred13.sz k : ℝ) ≤ NSAux11.oneDivMul2 k / k ∧ NSAux11.oneDivMul2 k /
        k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((NSAux11.fn259 (Fintype.card ι) n k s + 2) *
        (k + 1)) + 2 ≤ NSAux11.oneDivMul2 k / k * Pred13.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h6 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : NSAux11.oneDivMul2 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold NSAux11.oneDivMul2; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h8 : 24 * (k:ℝ) ^ 3 ≤ Pred13.sz k :=
      by exact_mod_cast (show 24 * k ^ 3 ≤ Pred13.sz k by have := Pred13.le24 k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith










end ExplicitBounds2.NSFactPrimeLt
