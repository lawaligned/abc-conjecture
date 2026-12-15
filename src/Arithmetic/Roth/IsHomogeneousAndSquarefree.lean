import Arithmetic.Roth.CoefficientNorm

section

noncomputable section
namespace Arithmetic2.Roth2
open MvPolynomial

def sumMemRangeMulSub (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((2 * n - 1).choose (n + i) : ℝ) * s ^ (n + i) * (1 - s) ^ (n - 1 - i)

def LeAndMulSumMemOne (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * sumMemRangeMulSub n (1 / κ) ≤ 1

def maxAbsDef (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|

def IsHomogeneousAndSquarefree (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)

def IsCoprimeImpEvalDef (d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → evalDefMvPolynomial F x y ≠ 0 → C * (1 + Real.log (fn205 F)) ≤ Real.log (maxAbsDef x y) →
    ((d : ℝ) - κ - β) * Real.log (maxAbsDef x y) < Real.log |(evalDefMvPolynomial F x y : ℝ)|

def LeImpLeImpZero : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, LeAndMulSumMemOne n d κ → β ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousAndSquarefree d F → IsCoprimeImpEvalDef d κ β C F

def LeImpLeImpLeAnd (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, LeAndMulSumMemOne n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousAndSquarefree d F → IsCoprimeImpEvalDef d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def ExistsImpComputable8 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ LeImpLeImpLeAnd fun n d t => C (n, d, t)

def LeAndMul (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)

def LeImpLe2 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, LeAndMul n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousAndSquarefree d F → IsCoprimeImpEvalDef d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def PolynomialNatDegreeEq (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C * (1 + Real.log (coefficientNorm f)) ≤ Real.log y →
      (y : ℝ) ^ (-2 - ε) < |α - x / y|

def LeImpZero5 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, PolynomialNatDegreeEq d ε C

def LeImpPolynomialNat (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → PolynomialNatDegreeEq d (1 / ((t : ℝ) + 1)) (C d t)

def ExistsImpComputable7 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ LeImpPolynomialNat fun d t => C (d, t)

theorem leAnd_div_and_one : LeAndMulSumMemOne 2 3 (11 / 4) ∧ 1 / ((4 : ℕ) + 1 : ℝ) ≤ (3 : ℕ) - (11 / 4 : ℝ) := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num⟩
  simp [sumMemRangeMulSub, Finset.sum_range_succ, Nat.choose]
  norm_num

theorem leAnd_div : LeAndMul 15 3 (11 / 4) := by
  refine ⟨by norm_num, ?_⟩
  norm_num

theorem zero_pow_sub_mul :
    (X 0 ^ 3 - C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (5 : ℤ) 4 ∧ evalDefMvPolynomial (X 0 ^ 3 - C 2 * X 1 ^ 3) 5 4 = -3 := by
  have h2 : (C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 := by
    simpa using (isHomogeneous_C (Fin 2) (2 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 3)
  refine ⟨(isHomogeneous_X_pow _ _).sub h2, ?_, ?_⟩
  · exact ⟨1, -1, by norm_num⟩
  · norm_num [evalDefMvPolynomial]

end Arithmetic2.Roth2
