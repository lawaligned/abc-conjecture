import Arithmetic.ExplicitBounds.Curves.AevalOneDefEqMap

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial CoreLib.JetTheory.Jet

def zeroOneDef : Fin 3 → Fin 5 := ![0, 1, 2]

def isLtDefRenameEq (l : Fin 5) (j : Fin 2) : VarT defFieldFact := ⟨(l, (j : ℕ)), j.isLt⟩

def renameEqGt (K : Type) [CommRing K] : mvPolynomialFinDefEqGtCommRing K →ₐ[K] Alg K defFieldFact :=
  MvPolynomial.rename fun v => isLtDefRenameEq (zeroOneDef v.1) v.2

def oneCoeffDef {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K :=
  fun v => (ζ (zeroOneDef v.1)).coeff v.2

def eval₂MapGenPt (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (Alg K defFieldFact) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (genPt p defFieldFact K)
    (eval₂RenameZeroSubMul G m0 q)

def eval₂MapEqGt (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) : mvPolynomialFinDefEqGtCommRing K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (eqGtEqZeroEq p K)
    (fn53 G)).coeff i

end ExplicitBounds2.Curves
