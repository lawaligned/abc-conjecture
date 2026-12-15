import Arithmetic.ExplicitBounds.NSAddLePow.ChoiceSections
import Arithmetic.ExplicitBounds.Zero.FactPrime13
import Arithmetic.ExplicitBounds.Zero.HeightResidue
import Arithmetic.ExplicitBounds.Zero.HeightFnFintypeMv
import Arithmetic.ExplicitBounds.FinFintypeSub.MvPolynomial3
import Arithmetic.ExplicitBounds.PosPath.SharpInequalityAtOneDivAddOneAnd
import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.Lemmas
import Arithmetic.ExplicitBounds.NSFieldAlgebraMv.HeightRoot
import Arithmetic.AuxPoly.FactPrime12
import Arithmetic.ExplicitBounds.NSAddCardAdd.MvPolynomial
import Arithmetic.ExplicitBounds.MvPolynomialFinPolynomial.FieldChar
import Arithmetic.ExplicitBounds.MvPolynomialFinPolynomial.CommRing
import Arithmetic.ExplicitBounds.NSAlgOfSize.FieldChar2

namespace ExplicitBounds2.NS393.NSAddLePow
open Arithmetic2 Arithmetic2.V NS393.Zero4 Arithmetic2.V.EffectiveForm NS393.NSZeroLt

theorem heightFn_fintypeMv3 (a : ℕ) : Le2 (heightFn a 7) (FintypeMvPolynomialUnit5 a) :=
  heightFn_fintypeMv2 andPow4 powAdd heightResidue2 holdsWith
      predImp10
    predImp11 predImp12 predImp18 predImp19
        predImp6
    predImp16 mvPolynomial7 factPrime35 Assembly.intCriterion_holds'
        NSOneLeOne.powLe_mulAdd
    (NSAlgAlgEq.fn121 factPrime118) AuxPoly.elim
        NSAddCardAdd.mvPolynomial9 a

theorem fintypeDecidable_heightFn2 {i : ℕ} (hi : 8 ≤ i) (a : ℕ) : FintypeDecidableEqFintypeImpFinImp a (heightFn a i) :=
  fintypeDecidable_heightFn (choiceSections FinFintypeSub.mvPolynomial25) NSCommRingFin.factPrime114
      NSAddCardAdd.mvPolynomial12 andPow4 factPrime152
      factPrime157
    factPrime126 (fun a => aux473 (NSFieldAlgebraMv.heightRoot andPow4) a
      NSAlgOfSize.NSAndJumpOne.fieldChar13 ExplicitBounds2.MvPolynomialFinPolynomial.fieldChar2
          ExplicitBounds2.MvPolynomialFinPolynomial.commRing15) heightFn_fintypeMv3 hi a

theorem zeroLt35 : ZeroLtImpLePow := PosPath.integerSimple.fn84 andPow4 finImp14
    (fintypeDecidable_heightFn2 le_rfl)

theorem aux50 : (∀ d n : ℕ, AbcStatement2.SharpInequalityAt d (1 / (n + 1)) (fn285 d n)) ∧
    AbcStatement2.SharpInequalityAtOneDiv :=
  PosPath.sharpInequalityAt_one_div_add_one_and andPow4 (fintypeDecidable_heightFn2 le_rfl) ExistsFinImpMvPolynomialFin.fn111 finImp_mulAdd
      NSEq.lt_mulAdd_mul_log

end ExplicitBounds2.NS393.NSAddLePow

theorem ExplicitBounds2.fn285 : AbcStatement2.SharpInequalityAllDegrees := ExplicitBounds2.NS393.NSAddLePow.aux50.2
