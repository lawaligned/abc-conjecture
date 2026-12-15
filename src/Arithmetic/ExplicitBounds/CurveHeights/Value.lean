import Arithmetic.ExplicitBounds.CurveHeights.FieldNumberFieldLe

noncomputable section
namespace ExplicitBounds2.CurveHeights2.NSAevalOneEval
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

def fn282 (u v : F) : MvPolynomial (Fin 3) F →ₐ[F] (mvPolynomialFinSection F)[X] :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0) + Polynomial.C
      (MvPolynomial.C u) * Polynomial.X,
    Polynomial.X, Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X]

def one3 (G : MvPolynomial (Fin 3) F) (u v : F) : (mvPolynomialFinSection F)[X] :=
  Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * fn282 u v G

def value2 {L : Type} [Field L] (H : (mvPolynomialFinSection L)[X]) (x y z : L) : L :=
  H.eval₂ (MvPolynomial.eval ![x, z]) y

def lift (L : Type) [Field L] [Algebra F L] (H : (mvPolynomialFinSection F)[X]) : (mvPolynomialFinSection L)[X] :=
  H.map (MvPolynomial.map (algebraMap F L))

end ExplicitBounds2.CurveHeights2.NSAevalOneEval
