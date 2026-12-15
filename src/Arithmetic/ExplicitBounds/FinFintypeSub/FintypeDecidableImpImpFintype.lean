import Arithmetic.ExplicitBounds.FinFintypeSub.MvPolynomialImpImpFintypeImpImpFintype

section

namespace ExplicitBounds2.NS393.FinFintypeSub
open NS393.Zero4 NS393.NSAddLePow

def addPowMul (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def LeImpLeImpLe : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + mulAddOne6 N s' W ≤ addPowMul a g ∧ mulAddMul3 N g W D l' ≤ addPowMul a g ∧
    2 * (mulAddMulAddFinFintype N g W D l' + 1) * (mulAddOne6 N s' W * mulAddMul3 N g W D l' + 1) ≤ addPowMul a g ∧
    mulAddOne3 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ addPowMul a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        addPowMul a g ∧
    addPowMul a g ≤ addPowAdd a g

def FintypeDecidableImpImpFintype : Prop := FintypeDecidableEqFintypeImpImpFin → ImpFintypeDecidableEqFintypeFintypeImp → FintypeDecidableEqMatrix → FintypeDecidableEqStructAbsFinite →
  FintypeDecidableEqFintypeFintypeImpStruct → LeImpLeImpLe → MvPolynomialImpAndPow

end ExplicitBounds2.NS393.FinFintypeSub
