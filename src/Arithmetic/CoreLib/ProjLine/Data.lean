module

public import Arithmetic.CoreLib.ProjLine.BoxProdFinMulEqGt

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

structure Data2 (M : FinSystem.{0} K) (k : ℕ) where
  g : Fin k → Matrix (Fin 2) (Fin 2) K
  det : ∀ v, (g v).det ≠ 0
  field16 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0
  z : Fin k → M.F
  R : Fin k → ℕ
  int : ∀ v, IntegralIn (z v) (R v)

namespace Data2
variable {k : ℕ} (D : Data2 M k)
def eq_add : ℕ := ∑ v, D.R v
def mulSum (v : Fin k) (p : K × K) : K := D.g v 0 0 * p.1 + D.g v 0 1 * p.2
def Pred49 (p : K × K) : Prop := p ≠ 0 ∧ ∀ v, D.mulSum v p ≠ 0
def fn138 (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (boxProd fun j : Fin e => (D.z v).step (D.R v - j)).map (linFactorZeroPow (D.g v) e)
def addOne (e e' : ℕ) : M.Sub (Fin e') := ⨆ i : Fin (e' - e + 1), (D.fn138 e).map (mulMatrix (X ^ (i : ℕ)) e e')
def mul11 : K[X] := ∏ v, linFactor (D.g v) 0 ^ (2 * D.R v)
def add3 (e : ℕ) : fn2 M := fun e' =>
  (D.addOne (min e (2 * D.eq_add + 1)) (e' + 2 * D.eq_add)).pullback (mulMatrix D.mul11 e' (e' + 2 * D.eq_add))
def fn258 (e : ℕ) : ℝ := FinSystem.dimOf (D.fn138 e) - FinSystem.dimOf (D.fn138 (e - 1))
def fn248 (a : ℝ) : ℕ := ((D.eq_add : ℤ) - ⌈a⌉ + 1).toNat

def sumSub (𝔟 : SatIsSaturatedNamespace M) : ℝ := ∑ v, 𝔟.sub3 (D.g v) (D.z v) (D.R v) - 𝔟.fn179
def sum3 (c : Struct21 M) : ℝ := ∑ v, c.sub3 (D.g v) (D.z v) (D.R v) - c.fn179
end Data2
end ProjLine
end CoreLib
