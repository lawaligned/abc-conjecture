import Arithmetic.ExplicitBounds.NSAddLePow.ChoiceSectionsModel
import Arithmetic.ExplicitBounds.NSAddLePow.LeTower
import Arithmetic.ExplicitBounds.NSAddLePow.DefEqLeadCastSucc
import Arithmetic.ExplicitBounds.NSAddLePow.FieldPolynomial
import Arithmetic.ExplicitBounds.NSAddLePow.SumMulTotalDegreeLeMul
import Arithmetic.ExplicitBounds.NSAddLePow.HasseDerivEqnNatEqnOrder
import Arithmetic.ExplicitBounds.NSAddLePow.FieldNumber
import Arithmetic.ExplicitBounds.NSAddLePow.FieldPolynomial3
import Arithmetic.ExplicitBounds.NSAddLePow.SumScaleMul
import Arithmetic.ExplicitBounds.NSAddLePow.LinearIndependentRightInlRow
import Arithmetic.ExplicitBounds.NSAddLePow.FinSupportDef

namespace ExplicitBounds2.NS393.PosPath
open NS393.NSAddLePow NS393.Zero4

theorem integerSimple : IntegerSimpleRelation where
  integer := finImp14
  fn84 := andPow
  simple := finImp4
  field136 := fieldPolynomial2
  relation := finImp12
  height := fieldNumber58
  mono := fintypeDecidable7
  fieldPolynomial := fieldPolynomial4
  field12 := finImp11
  step := finImp19
  finImp := finImp6
  bound := leTower

theorem sharpInequalityAt_one_div_add_one_and (field133 : AndPowLe) (gate : ∀ a, FintypeDecidableEqFintypeImpFinImp a (heightFn a 8))
    (symbols : ExistsFinImpMvPolynomialFin)
    (finImp : NSEq.FinImpStructAddOne NSEq.FinImpStructAddOne.mulAddMulAddAddMul) (zero :
        NSEq.FieldNumberFieldFinrank30 NSEq.mulAddOneTheoremField) :
    (∀ d n : ℕ, AbcStatement2.SharpInequalityAt d (1 / (n + 1)) (NSAddLePow.fn285 d n)) ∧ AbcStatement2.SharpInequalityAtOneDiv :=
  sharpInequalityAt_one_div_add integerSimple field133 gate symbols finImp zero NSEq.finImp15

end ExplicitBounds2.NS393.PosPath
