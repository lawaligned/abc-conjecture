import Mathlib

section

noncomputable section
namespace Arithmetic2.Roth2
open MvPolynomial

def wt (a b : ℕ) : Fin 2 → ℕ := ![a, b]

def evalDefMvPolynomial (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ

def fn205 (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, |(Φ.coeff m : ℝ)|

def maxAbsPow (a b : ℕ) (x y : ℤ) : ℝ := max (|(x : ℝ)| ^ ((1 : ℝ) / a)) (|(y : ℝ)| ^ ((1 : ℝ) / b))

def sqrtMulAdd (a b δ : ℕ) : ℝ := Real.sqrt (δ * (a + b))

structure Data2 (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop where
  pos : 0 < a
  le : a ≤ b
  field42 : Nat.Coprime a b
  le24 : a + b < δ
  iso : IsWeightedHomogeneous (wt a b) Φ δ
  squarefree2 : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Φ)
  eqOneAnd : (a = 1 ∧ b = 1) ∨ (¬ (X 0 : MvPolynomial (Fin 2) ℤ) ∣ Φ ∧ ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ Φ)

def Pred66 (a b δ : ℕ) (β C0 C1 : ℝ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, evalDefMvPolynomial Φ x y ≠ 0 → C0 + C1 * Real.log (fn205 Φ) ≤ Real.log (maxAbsPow a b x y) →
    maxAbsPow a b x y ^ ((δ : ℝ) - sqrtMulAdd a b δ - β) < |(evalDefMvPolynomial Φ x y : ℝ)|

def ZeroLtImpLeSub : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - sqrtMulAdd a b δ →
    ∃ C0 C1 : ℝ, ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ → Pred66 a b δ β C0 C1 Φ

def ZeroLtImp8 : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - sqrtMulAdd a b δ →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ → ∃ C0 : ℝ, Pred66 a b δ β C0 0 Φ

def ExistsImpComputable9 : Prop :=
  ∃ C0 C1 : ℕ × ℕ × ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - sqrtMulAdd a b δ →
      ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ →
        Pred66 a b δ (1 / ((n : ℝ) + 1)) (C0 (a, b, δ, n)) (C1 (a, b, δ, n)) Φ

def OneDivAdd2 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - sqrtMulAdd a b δ → ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ →
    Pred66 a b δ (1 / ((n : ℝ) + 1)) (C0 a b δ n) (C1 a b δ n) Φ

def MvPolynomialFinIsHomogeneous (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, F.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ x y : ℤ, evalDefMvPolynomial F x y ≠ 0 → C0 + C1 * Real.log (fn205 F) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) →
      max |(x : ℝ)| |(y : ℝ)| ^ ((d : ℝ) - Real.sqrt (2 * d) - β) < |(evalDefMvPolynomial F x y : ℝ)|

def LeImpZero3 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, MvPolynomialFinIsHomogeneous d β C0 C1

def coefficientNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

def PolynomialNatDegreeEqImpIrreducible (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C0 + C1 * Real.log (coefficientNorm f) ≤ Real.log y →
      (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < |α - x / y|

def LeImpZero2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, PolynomialNatDegreeEqImpIrreducible d β C0 C1

def ExistsImpComputableAndComputable : Prop :=
  ∃ C0 C1 : ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
      MvPolynomialFinIsHomogeneous d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n)) ∧
      PolynomialNatDegreeEqImpIrreducible d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n))

def LeImpOneDivAdd (C0 C1 : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
    MvPolynomialFinIsHomogeneous d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n) ∧ PolynomialNatDegreeEqImpIrreducible d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n)

def PowNePow (β r3 : ℝ) : Prop :=
  ∀ x y : ℤ,
    (x ^ 3 ≠ y ^ 2 → r3 ≤ maxAbsPow 2 3 x y → maxAbsPow 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|) ∧
    (4 * x ^ 3 ≠ y ^ 2 → r3 ≤ maxAbsPow 2 3 x y →
      maxAbsPow 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((4 * x ^ 3 - y ^ 2 : ℤ) : ℝ)|)

def ZeroLtImp13 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ r3 : ℝ, PowNePow β r3

def OneDivAdd (r3 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → PowNePow (1 / ((n : ℝ) + 1)) (r3 n)

def zeroMulPow (c : Fin 4 → ℤ) (x y : ℤ) : ℤ := c 0 * x ^ 3 + c 1 * x ^ 2 * y + c 2 * x * y ^ 2 + c 3 * y ^ 3

def onePowMul (c : Fin 4 → ℤ) : ℤ :=
  c 1 ^ 2 * c 2 ^ 2 - 4 * c 0 * c 2 ^ 3 - 4 * c 1 ^ 3 * c 3 - 27 * c 0 ^ 2 * c 3 ^ 2 + 18 * c 0 * c 1 * c 2 * c 3

def onePowSub (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (c 1 ^ 2 - 3 * c 0 * c 2) * x ^ 2 + (c 1 * c 2 - 9 * c 0 * c 3) * x * y + (c 2 ^ 2 - 3 * c 1 * c 3) * y ^ 2

def mulZeroPow (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (27 * c 0 ^ 2 * c 3 - 9 * c 0 * c 1 * c 2 + 2 * c 1 ^ 3) * x ^ 3
  + (27 * c 0 * c 1 * c 3 - 18 * c 0 * c 2 ^ 2 + 3 * c 1 ^ 2 * c 2) * x ^ 2 * y
  + (-27 * c 0 * c 2 * c 3 + 18 * c 1 ^ 2 * c 3 - 3 * c 1 * c 2 ^ 2) * x * y ^ 2
  + (-27 * c 0 * c 3 ^ 2 + 9 * c 1 * c 2 * c 3 - 2 * c 2 ^ 3) * y ^ 3

theorem mul_onePow_pow_sub (c : Fin 4 → ℤ) (x y : ℤ) :
    4 * onePowSub c x y ^ 3 - mulZeroPow c x y ^ 2 = 27 * onePowMul c * zeroMulPow c x y ^ 2 := by
  unfold onePowSub mulZeroPow onePowMul zeroMulPow; ring

def sqrtDivAdd (β : ℝ) : ℝ := Real.sqrt (15 / 2) + β / 2

def FinImpOnePow (β r3 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (x y : ℤ), onePowMul c ≠ 0 → zeroMulPow c x y ≠ 0 → r3 ≤ maxAbsPow 2 3 (onePowSub c x y) (mulZeroPow c x y) →
    maxAbsPow 2 3 (onePowSub c x y) (mulZeroPow c x y) ^ (6 - 2 * sqrtDivAdd β) < 27 * |(onePowMul c : ℝ)| * (zeroMulPow c x y : ℝ) ^ 2

def ZeroLtImp12 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ r3 : ℝ, FinImpOnePow β r3

def maxAbsZero (c : Fin 4 → ℤ) : ℝ := max (max |(c 0 : ℝ)| |(c 1 : ℝ)|) (max |(c 2 : ℝ)| |(c 3 : ℝ)|)

def FinImpZeroNeZero (β r3 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → zeroMulPow c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y → 30 * maxAbsZero c * max 1 r3 ≤ y →
      (2 * maxAbsZero c * y) ^ (-sqrtDivAdd β) / 150 < |α - x / y|

def ZeroLtImp10 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ r3 : ℝ, FinImpZeroNeZero β r3

def Le3 (r3 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 →
    FinImpOnePow (1 / ((n : ℝ) + 1)) (r3 n) ∧ FinImpZeroNeZero (1 / ((n : ℝ) + 1)) (r3 n)

def ZeroLtAndZeroLt : Prop := ZeroLtImpLeSub ∧ ZeroLtImp8 ∧ LeImpZero3 ∧ LeImpZero2 ∧ ZeroLtImp13 ∧ ZeroLtImp12 ∧ ZeroLtImp10
def ExistsImpAndExistsImp : Prop := ExistsImpComputable9 ∧ ExistsImpComputableAndComputable

end Arithmetic2.Roth2
