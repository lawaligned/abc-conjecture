module

public import Arithmetic.CoreLib.ProjLine.Lemmas4Imports

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine
section ProjLine
variable {K : Type} [Field K] (M : FinSystem.{0} K)
abbrev subUnitAbbrev := M.Sub Unit
abbrev bool2 := RFiltration (subUnitAbbrev M)
variable {M}
theorem ptMatrix_ptMatrix (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    ptMatrix (N.equivFin.symm v).1 0 0 * ptMatrix (N.equivFin.symm w).1 0 1 ≠
      ptMatrix (N.equivFin.symm v).1 0 1 * ptMatrix (N.equivFin.symm w).1 0 0 := by
  have key : ∀ a b : OnePoint K, a ≠ b → ptMatrix a 0 0 * ptMatrix b 0 1 ≠ ptMatrix a 0 1 * ptMatrix b 0 0 := by
    intro a b h
    cases a <;> cases b <;> simp_all [ptMatrix, eq_comm]
  exact fun v w hvw => key _ _ fun h => hvw (N.equivFin.symm.injective (Subtype.ext h))
def eqPtMatrixSymm (N : Finset (OnePoint K)) (z : OnePoint K → bool2 M) (R : ℕ) : Data2 M N.card where
  g v := ptMatrix (N.equivFin.symm v).1
  det v := by rw [ptMatrix_det_eq_one]; exact one_ne_zero
  field16 := ptMatrix_ptMatrix N
  z v := fn54 R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := integralIn10 R _
variable [Infinite K]
def eqPtPointOfDef (N : Finset (OnePoint K)) (z : OnePoint K → bool2 M) (R : ℕ) (s : OnePoint K) : bool2 M :=
  (eqPtMatrixSymm N z R).eqGtTheoremPred.eq20 (pointOf s)
open Classical in
def eqGtSmulEq (Λ : Struct34 K) (N : Finset (OnePoint K)) (z : OnePoint K → bool2 M) (f : ℕ) : Data2 M (N.image (Λ.fn21 f)).card :=
  eqPtMatrixSymm (N.image (Λ.fn21 f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
def invSmulEqGt (Λ : Struct34 K) (N : Finset (OnePoint K)) (z : OnePoint K → bool2 M) (s : OnePoint K) (f : ℕ) : bool2 M :=
  (Λ.Q f)⁻¹ • (eqGtSmulEq Λ N z f).eqGtTheoremPred.eq20 (pointOf (Λ.fn21 f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev fn21 (e : ℕ) : OnePoint K → OnePoint K := (Struct34.frobIter K p).fn21 e
def frobLimit (N : Finset (OnePoint K)) (z : OnePoint K → bool2 M) (s : OnePoint K) : bool2 M :=
  haveI : Nonempty (bool2 M) := ⟨0⟩
  limUnder atTop (invSmulEqGt (Struct34.frobIter K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem injective_map_algebraMap_zMod [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) :=
  Option.map_injective (algebraMap (ZMod p) K).injective
def ptEmb [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), injective_map_algebraMap_zMod p⟩

end ProjLine
end CoreLib.ModP
