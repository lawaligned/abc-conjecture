import Arithmetic.Assembly.Transfer
import Arithmetic.E.Lifting.Lifts
import Arithmetic.ExplicitBounds.FinsetPrimesMem.FinsetPrimesMem

namespace Arithmetic2.Assembly
def liftBound (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.Lifting.liftExp n * 530)
end Arithmetic2.Assembly

noncomputable section
namespace Arithmetic2.Assembly
open E CoreLib Lifting

def GlobalSystemDegreeFnStruct : Prop := ∀ {A : GlobalSystem} (d : DegreeFn A), d.Struct65 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((ExplicitBounds2.maxDefMulPow 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (liftExp n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : ExplicitBounds2.FinsetPrimesMem d n, ExplicitBounds2.PowDivLe S (liftExp n) J t ∧
    ExplicitBounds2.LogLeAnd n (liftExp n) (liftExp n * 530) S.field105 J t ∧ S.sizes = 𝔖
def ZeroLtImpOneLe : Prop := ∀ (n : ℕ) (Q J : ℝ), 0 < n → 1 ≤ Q → (Q * 3 ^ (100 * n ^ 2)) ^ (liftExp n * 530) ≤ J →
  ∃ t : ℝ, Q ≤ t ∧ t ^ (liftExp n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t
def LeImpThreshold : Prop := ∀ j : ℕ, 2 ≤ j → AbcSetup.threshold (criterionBound liftBound) j ≤ AbcStatement2.tower2 2 (12 * j + 65)

def LiftsImpGlobalSystem : Prop := Lifts → GlobalSystemDegreeFnStruct
def ZeroLtImpGlobalSystem : Prop := ZeroLtImpOneLe → GlobalSystemDegreeFnStruct → ProblemImpZeroZero liftBound
def SizeBoundImpSizeBound : Prop := AbcSetup.SizeBound → SizeBoundImpLe → LeImpThreshold

theorem intCriterion_of_parts (span : AuxPoly.FactPrimeLt AuxPoly.fn259) (arg55 : TransferProp transferBound)
    (t3 : TransferPropTransferBoundImp) (loc : FactPrimeImpProblemImp) (fn14 : AbcSetup.RatToInt) {L : ℕ → ℕ → ℕ} (rule : ProblemImpZeroZero L) :
    AbcSetup.HoldsWithBound IntCriterion (criterionBound L) :=
  fn14 _ (loc span _ (t3 arg55 L rule))

section
variable (field23 : ∀ j, 2 ≤ j → AbcSetup.AbcBeyond j (AbcSetup.threshold (criterionBound liftBound) j)) (tower2 : LeImpThreshold)
include field23 tower2

theorem abc_of_beyond (nat : AbcSetup.BeyondToUniform) (n : ℕ) : AbcStatement2.NaturalInequalityAt2 (1 / (n + 1)) (AbcStatement2.tower2 3 (12 * n + 90) : ℕ) :=
  nat n _ (12 * (n + 2) + 65) (tower2 _ (by omega)) (field23 _ (by omega))

theorem tripleLog_of_beyond (h : AbcSetup.BeyondToTripleLog) : AbcSetup.TripleLogBound (12 : ℕ) (78 : ℕ) :=
  h 12 65 (by norm_num) fun j hj => ⟨_, tower2 j hj, field23 j hj⟩
end

end Arithmetic2.Assembly
