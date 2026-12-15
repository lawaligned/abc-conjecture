import Arithmetic.ExplicitBounds.CurveHeights.Value
import Arithmetic.ExplicitBounds.NormEqNormMap

noncomputable section
namespace ExplicitBounds2.CurveHeights2.NSAevalOneEval
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

theorem map_algebraMap_eq_lift (L : Type) [Field L] [Algebra F L] {G : (mvPolynomialFinSection F)[X]} (hG : G.Monic) (H : (mvPolynomialFinSection F)[X]) :
    MvPolynomial.map (algebraMap F L) (eq52 G H) = eq52 (lift L G) (lift L H) :=
  norm_eq_norm_map (MvPolynomial.map (algebraMap F L)) hG H

end ExplicitBounds2.CurveHeights2.NSAevalOneEval
