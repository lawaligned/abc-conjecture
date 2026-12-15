import Arithmetic.AbcSetup.Polynomials
import Arithmetic.E.RatCriterion
import Arithmetic.AbcStatement.Tower
import Arithmetic.G.Lemmas
import Arithmetic.G.NSAbsEqDep.FintypeDecidable
import Arithmetic.G.FintypeDecidableEqDep
import Arithmetic.G.EqGtDep
import Arithmetic.G.EqAbsEqDep
import Arithmetic.E.NSEq.GlobalSystem3
import Arithmetic.E.NSEq.GlobalSystem
import Arithmetic.E.NSEq.FintypeDecidable
import Arithmetic.E.NSEq.GlobalSystem2
import Arithmetic.E.NSEq.Lemmas
import Arithmetic.E.NSAddOneAdd.Defs
import Arithmetic.NSDef.FinsetMemPow
import Arithmetic.AuxPoly.Defs

namespace Arithmetic2.AbcSetup
open E
def innerBound (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def ratToIntBound (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

def logDepth (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ logDepth j
def numPowers (j : ℕ) : ℕ := 600 * j
def twistBy (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def DParam (j : ℕ) : ℕ := 10 * twistBy j * (2 * logDepth j + 5)
def NParam (j : ℕ) : ℕ := 2 * DParam j + 77 * twistBy j
def size (j : ℕ) : ℕ := sizeBound (numPowers j) (NParam j) (AuxPoly.auxDegree 2 (depth j) (NParam j))
def threshold (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * numPowers j + 5) 2 (depth j + 1) (size j) + 2
end Arithmetic2.AbcSetup

noncomputable section
namespace Arithmetic2.AbcSetup
open E CoreLib

def HoldsWithBound (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def RatToInt : Prop := ∀ F, HoldsWithBound RatCriterion F → HoldsWithBound IntCriterion (ratToIntBound F)

def DimCountHolds : Prop := ∀ h t : ℕ, 1000 ≤ t →
  DimCount.Holds 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def ParamsOk : Prop := ∀ j : ℕ, 2 ≤ j → ParamIneq j (numPowers j) (depth j) (DParam j) (NParam j) ∧ 1000 ≤ twistBy j ∧
  3 * numPowers j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def MainReduction : Prop := DimCountHolds → ParamsOk → AuxPolyExists → CriterionGivesAbc →
  ∀ B, HoldsWithBound IntCriterion B → ∀ j, 2 ≤ j → AbcBeyond j (threshold B j)
def SizeBound : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def BeyondToUniform : Prop := ∀ n B x : ℕ, B ≤ AbcStatement2.tower2 2 x → AbcBeyond (n + 2) B →
  AbcStatement2.NaturalInequalityAt2 (1 / (n + 1)) (AbcStatement2.tower2 3 (x + 1) : ℕ)
def TripleLogBound (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (AbcStatement2.naturalRadical2 (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def BeyondToTripleLog : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ AbcStatement2.tower2 2 (A * j + C), AbcBeyond j B) →
  TripleLogBound A (A + C + 1 : ℕ)

end Arithmetic2.AbcSetup
