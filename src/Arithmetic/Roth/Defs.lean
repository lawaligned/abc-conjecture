import Arithmetic.Roth.CoefficientNorm

section

noncomputable section
namespace Arithmetic2.Roth2

def zeroMulPowAddOne (c : Fin 4 → ℤ) : Polynomial ℂ :=
  Polynomial.C (c 0 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (c 1 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (c 2 : ℂ) * Polynomial.X + Polynomial.C (c 3 : ℂ)

def FinImpZero (β r3 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → zeroMulPow c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y →
    15 * (zeroMulPowAddOne c).mahlerMeasure * max 1 r3 ≤ y →
      ((zeroMulPowAddOne c).mahlerMeasure * y) ^ (-sqrtDivAdd β) / 150 < |α - x / y|

def ZeroLtImp9 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ r3 : ℝ, FinImpZero β r3

def OneDivAddOneLe (r3 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → FinImpZero (1 / ((n : ℝ) + 1)) (r3 n)

end Arithmetic2.Roth2
