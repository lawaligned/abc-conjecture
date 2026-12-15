import Arithmetic.Roth.MulLogAdd

section

namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2

def addPowMulAddDef (S N : ℕ) : ℕ := (N + S + 4) ^ (2 * S + 2)

def addPowMulSub (n d t : ℕ) : ℕ := addPowMulAddDef (2 * (n - 1)) (mulPowMul2 n d t) + subOneMul n d t + 4 * n

def mulAddPowAdd (n d t : ℕ) : ℕ := 6 * addPowMulSub n d t + mulPowMul2 n d t + 8 * (d + 2)

def defLeImpImp (B : ℕ → ℕ) (n d t : ℕ) : ℕ :=
  addOneMulAddPow (addOneMul3 (B (mulAddPowAdd n d t)) (B (mulAddPowAdd n d t)) (mulAddPowAdd n d t)) d

def LeImpLe (k : ℕ → ℕ → ℕ → ℕ) (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, OneLeAnd n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      MvPolynomialFinIsHomogeneousImpEvalDef n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

end ExplicitBounds2.RothTheorem2
