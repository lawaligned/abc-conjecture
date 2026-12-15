import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FinrankAlgebraicNumbers2Def

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module Arithmetic2.D

variable {R : Type*} [CommRing R]

def eval₂RingHomComp (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  MvPolynomial.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) ![C X, X] G

def sumMemRange4 (δ : ℕ) (e : R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (δ + 1), C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)

def powEval₂RingHomCompNatDegree (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  X ^ (eval₂RingHomComp G).natDegree + ∑ j ∈ Finset.range (eval₂RingHomComp G).natDegree,
    C (sumMemRange4 δ e ((eval₂RingHomComp G).coeff j) * sumMemRange4 δ e
        (eval₂RingHomComp G).leadingCoeff ^ ((eval₂RingHomComp G).natDegree - 1 - j)) *
      X ^ j

end ExplicitBounds2.NSOneAlgebraMap
