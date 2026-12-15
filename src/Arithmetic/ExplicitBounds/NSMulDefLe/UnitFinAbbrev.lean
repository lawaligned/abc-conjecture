import Arithmetic.E.RatCriterion

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open MvPolynomial

abbrev UnitFinAbbrev (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)

abbrev FinSectionVariable (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def inrInlDef : UnitFinAbbrev ι φ s := Sum.inr (Sum.inl ())

def inrDefMulAdd (j : Fin s) (f : φ) (a : Fin 4) : UnitFinAbbrev ι φ s :=
  Sum.inr (Sum.inr ((j, f), a))

def mulAddOneMulPow (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2

def oneDivMulPowDef (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)

def mulPowDef (k : ℕ) : ℕ := 1000 * k ^ 8

def mulDefMulDef (k : ℕ) : ℕ := 4 * k

def mulDefSupEq (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(mulAddOneMulPow n k : ℝ) * τ l⌉₊

def supEqGtWeightDef (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a

def sumMem (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (UnitFinAbbrev ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a +
    Finsupp.single (inrInlDef : UnitFinAbbrev ι φ s) (E - Finsupp.weight w a)) (U.coeff a)

def oneDivMulAdd (n k : ℕ) : ℝ := (1 / (mulAddOneMulPow n k : ℝ) + oneDivMulPowDef k) / mulDefMulDef k

def absInlEq19 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : UnitFinAbbrev ι φ s → ℝ
  | Sum.inl l => mulDefSupEq n k τ l * oneDivMulAdd n k
  | Sum.inr (Sum.inl _) => oneDivMulAdd n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (mulDefMulDef k : ℝ)),
      supEqGtWeightDef (mulDefSupEq n k τ) (u j f) * oneDivMulAdd n k,
      (1 / 4 + oneDivMulPowDef k) / mulDefMulDef k,
      (1 / (mulAddOneMulPow n k : ℝ) + 2 * oneDivMulPowDef k) / mulDefMulDef k] : Fin 4 → ℝ) a

def addOneDiv (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / mulDefMulDef k

def ltZeroInrInl (s : ℕ) (j : ℕ) (f : φ) : UnitFinAbbrev ι φ s :=
  if h : j < s then inrDefMulAdd ⟨j, h⟩ f 0 else inrInlDef

def mulProdFin [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ :=
  M * ∏ j : Fin s, ∏ f, eval z (u j f)

def divMulLog (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((mulAddOneMulPow n k : ℝ) * Real.log q)⌉₊

def def5 (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ :=
  Nat.log q (eval z (u j f)).toNat

def absInlEq9 (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    UnitFinAbbrev ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ def5 q z u j f,
      ((q : ℤ) ^ divMulLog n k q J * (q : ℤ) ^ (def5 q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ divMulLog n k q J * (q : ℤ) ^ (def5 q z u j f + 1) -
        ((q : ℤ) ^ divMulLog n k q J * (q : ℤ) ^ (def5 q z u j f + 1)) %
          eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a

def absInlEqGtDivMul (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    UnitFinAbbrev ι φ s → ℕ
  | Sum.inl l => divMulLog n k q J * mulDefSupEq n k τ l
  | Sum.inr (Sum.inl _) => divMulLog n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![def5 q z u j f,
      divMulLog n k q J * supEqGtWeightDef (mulDefSupEq n k τ) (u j f),
      def5 q z u j f + 1, divMulLog n k q J + 1] : Fin 4 → ℕ) a

def absInlEqGtSumMem (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) : FinSectionVariable κ φ s → MvPolynomial (UnitFinAbbrev ι φ s) ℤ
  | Sum.inl i => sumMem (mulDefSupEq n k τ) (supEqGtWeightDef (mulDefSupEq n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) =>
    (![sumMem (mulDefSupEq n k τ) (supEqGtWeightDef (mulDefSupEq n k τ) (u j f)) (u j f) -
        X (inrDefMulAdd j f 0) * X (inrDefMulAdd j f 1),
      X (inrDefMulAdd j f 2) * X inrInlDef + X (inrDefMulAdd j f 3) * X (inrDefMulAdd j f 0) - 1] :
      Fin 2 → MvPolynomial (UnitFinAbbrev ι φ s) ℤ) a

end

end ExplicitBounds2.NSMulDefLe
