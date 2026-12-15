module

public import Arithmetic.CoreLib.ProjLine.TheoremImpStep
public import Arithmetic.CoreLib.ProjLine.PtMatrixDetEqOne

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

abbrev fn2 (M : FinSystem.{0} K) := ∀ e : ℕ, M.Sub (Fin e)
def fn2.MapEqAddLe (a : fn2 M) : Prop := ∀ α β e, (a e).map (eqAddOne α β e) ≤ a (e + 1)
def fn2.IsSaturated (a : fn2 M) : Prop := ∀ α β e, (α, β) ≠ 0 → (a (e + 1)).pullback (eqAddOne α β e) = a e
def fn2.iSupFinImp (a : fn2 M) : fn2 M := fun e =>
  ⨆ (m : ℕ) (l : Fin m → K × K) (_ : ∀ i, l i ≠ 0),
    (a (e + m)).pullback (mulMatrix (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m))
def zero4 (K : Type) [Field K] (q r e : ℕ) : Matrix (Fin ((e + q - 1 - r) / q)) (Fin e) K :=
  fun j i => if (i : ℕ) = q * j + r then 1 else 0
def fn2.pull (q : ℕ) (a : fn2 M) : fn2 M := fun e => ⨅ r : Fin q, (a _).pullback (zero4 K q r e)
end ProjLine
end CoreLib
