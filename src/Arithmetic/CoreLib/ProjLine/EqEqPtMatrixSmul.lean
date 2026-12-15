module

public import Arithmetic.CoreLib.ProjLine.LimUnderEqNrmPow

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] (Λ : Struct34 K) {M : FinSystem.{0} K}

def SatIsSaturatedNamespace.at (𝔟 : SatIsSaturatedNamespace M) (Λ : Struct34 K) (f : ℕ) : OnePoint K → M.Sub Unit := fun s => 𝔟.eq20 (pointOf (Λ.fn21 f s))
def Eq7 (x : OnePoint K → M.Sub Unit) (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) (ε : ℝ) : Prop :=
  𝔟.BddAboveRangeEq ∧ ∀ s, ModularVal.spread (x s) (𝔟.at Λ f s) ≤ ε
def GtZeroExistsDefPred (x : OnePoint K → M.Sub Unit) : Prop := ∀ ε > 0, ∃ f 𝔟, Eq7 Λ x f 𝔟 ε
def Pred36 (Λ : Struct34 K) (M : FinSystem.{0} K) : Type := {x : OnePoint K → M.Sub Unit // GtZeroExistsDefPred Λ x}

namespace Pred36
variable {Λ}
instance : PartialOrder (Pred36 Λ M) := Subtype.partialOrder _
@[ext] theorem ext {x y : Pred36 Λ M} (h : ∀ s, x.1 s = y.1 s) : x = y := Subtype.ext (funext h)
theorem gtZero13 {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) (f : ℕ) : GtZeroExistsDefPred Λ (𝔟.at Λ f) := fun ε hε =>
  ⟨f, 𝔟, h, fun s => by simp [ModularVal.spread, hε.le]⟩
def gen (Λ : Struct34 K) (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) : Pred36 Λ M := ⟨_, gtZero13 h f⟩
def fn262 (x : Pred36 Λ M) : ℝ := FinSystem.dimOf (x.1 OnePoint.infty)
def fn179 (x : Pred36 Λ M) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) (_ : Eq7 Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.fn179 / Λ.Q f)
def _root_.CoreLib.ProjLine.SatIsSaturatedNamespace.eqEqPtMatrixSmul (𝔟 : SatIsSaturatedNamespace M) (Λ : Struct34 K) (f : ℕ) (s : OnePoint K) (z : M.F) : ℝ :=
  𝔟.eqEq3 (ptMatrix (Λ.fn21 f s)) (Λ.Q f • z) / Λ.Q f
end Pred36
end ProjLine
end CoreLib
