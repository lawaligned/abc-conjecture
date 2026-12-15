module

public import Arithmetic.CoreLib.ModP.FrobLimitEqGtSmul
public import Arithmetic.CoreLib.ProjLine.AntiAntitoneEqGtStep

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

abbrev Mon (n : ℕ) : Type := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n)
def prodSumMul (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : Matrix (Mon n) (Mon n) K := fun m m' =>
  (∏ r, (∑ i, MvPolynomial.C (g r i) * MvPolynomial.X i) ^ m'.1 r : MvPolynomial (Fin 3) K).coeff
    (Finsupp.equivFunOnFinite.symm m.1)
def boxProdMonEq (g : Matrix (Fin 3) (Fin 3) K) (z : M.F) (R n : ℕ) : M.Sub (Mon n) :=
  (boxProd fun m : Mon n => z.step (R - m.1 0)).map (prodSumMul g n)
def mulTotalOfSub (x : M.F) (c : ℝ) : ℝ := c * M.totalOf - x.average
def nrmPowSub (x : M.F) (c : ℝ) : ℝ := (nrm x ^ 2 - (2 * c - 1) * x.average + c * (c - 1) * M.totalOf) / 2

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
def elimAlgebraMapZero (j : OnePoint (ZMod p)) (a : ZMod p) : Matrix (Fin 3) (Fin 3) K :=
  j.elim !![algebraMap _ K a, 0, 1; 1, 0, 0; 0, 1, 0] fun s => !![algebraMap _ K a, 1, algebraMap _ K s; 1, 0, 0; 0, 0, 1]
def mapPtEmbDef (K : Type) [Field K] [Algebra (ZMod p) K] : Finset (OnePoint K) := Finset.univ.map (ptEmb p)
def invFunPtEmbVariable (y : OnePoint (ZMod p) → M.F) : OnePoint K → M.F := fun v => y (Function.invFun (ptEmb p) v)
variable {p}
def invFunEqGt (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : OnePoint K → M.F :=
  invFunPtEmbVariable p fun t => t.elim z₀ (z j)
def invFunEqGtElimInfty (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) : OnePoint K → M.F :=
  invFunPtEmbVariable p fun t => t.elim (z OnePoint.infty b) fun s => z s (a + s * b)

variable (p) in
structure Plane2 (M : FinSystem.{0} K) where
  c : OppositePair M
  z : OnePoint (ZMod p) → ZMod p → M.F
  int : ∀ j a, IntegralIn (z j a) c.R
namespace Plane2
variable (P : Plane2 p M)
def E (n : ℕ) : M.Sub (Mon n) := boxProdMonEq 1 P.c.z P.c.R n ⊓ ⨅ j, ⨅ a, boxProdMonEq (elimAlgebraMapZero p j a) (P.z j a) P.c.R n
variable [Infinite K]
def mapPtInvFunInfty (j : OnePoint (ZMod p)) : M.F := eqPtPointOfDef (mapPtEmbDef p K) (invFunEqGt P.c.z P.z j) P.c.R OnePoint.infty
def mapPtInvFunInftyDefOnePoint (a b : ZMod p) : M.F := eqPtPointOfDef (mapPtEmbDef p K) (invFunEqGtElimInfty P.z a b) P.c.R OnePoint.infty
def H (j : OnePoint (ZMod p)) : M.F := (eqPtMatrixSymm (mapPtEmbDef p K) (invFunEqGt P.c.z P.z j) P.c.R).eqGtTheoremPred.fn275
  (ptMatrix OnePoint.infty) (by rw [ptMatrix_det_eq_one]; exact one_ne_zero) P.c
def fn151 : M.F := eqPtPointOfDef (mapPtEmbDef p K) (invFunPtEmbVariable p P.H) ((p + 1) * P.c.R) OnePoint.infty ⊞₂ (p : ℝ≥0) • P.c.z'
end Plane2
end CoreLib.ModP
