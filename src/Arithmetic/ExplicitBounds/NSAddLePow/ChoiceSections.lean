import Arithmetic.ExplicitBounds.Zero.FintypeDecidableHeightFn
import Arithmetic.ExplicitBounds.NSAddLePow.LeTower
import Arithmetic.ExplicitBounds.NSAddLePow.FactPrime
import Arithmetic.ExplicitBounds.NSAddLePow.FieldAbsolute
import Arithmetic.ExplicitBounds.NSAddLePow.ElimZeroOneMulEq
import Arithmetic.AbcStatement.SharpInequalityAllDegrees
import Arithmetic.ExplicitBounds.NSEq.RingHomIntegralClosure
import Arithmetic.ExplicitBounds.NSEq.FinAevalEqGt
import Arithmetic.ExplicitBounds.NSEq.MinpolyMvPolynomialMapAlgebraMap
import Arithmetic.ExplicitBounds.NSEq.PolynomialLe

namespace ExplicitBounds2.NS393.NSAddLePow
open NS393.Zero4

theorem choiceSections (model : MvPolynomialImpAndPow) : ChoiceSectionsModel :=
  ⟨fieldAbsolute, fieldMatrix, fieldAbsolute9, factPrime79, model, andPow3⟩

theorem finImp_mulAdd : NSEq.FinImpStructAddOne NSEq.FinImpStructAddOne.mulAddMulAddAddMul :=
    fun _ _ _ _ _ _ S hd hX hdb hrel =>
  NSEq.FinImpStructAddOne.nonempty_struct_add_one NSEq.mvPolynomial6 NSEq.leImp14
      NSEq.finImp8 NSEq.polynomialLe NSEq.polynomialRing
    (NSEq.imp12 NSEq.leImp14 (NSEq.finImp9
        NSEq.finImp8)) (fun _ => le_rfl) S hd hX hdb hrel

end ExplicitBounds2.NS393.NSAddLePow
