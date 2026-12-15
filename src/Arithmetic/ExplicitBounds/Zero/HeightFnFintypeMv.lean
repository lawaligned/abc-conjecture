import Arithmetic.ExplicitBounds.Zero.HoldsWithBoundIntCriterionCriterionBound
import Arithmetic.ExplicitBounds.Zero.FieldEqGtAlg
import Arithmetic.ExplicitBounds.Zero.FintypeMv
import Arithmetic.ExplicitBounds.Zero.EqGtLtZeroTheorem
import Arithmetic.ExplicitBounds.Zero.ImpFintype
import Arithmetic.ExplicitBounds.Zero.Lemmas4
import Arithmetic.ExplicitBounds.Zero.FactPrime23
import Arithmetic.ExplicitBounds.Zero.FintypeMv2
import Arithmetic.ExplicitBounds.Zero.PredImpFintypeMv4
import Arithmetic.ExplicitBounds.Zero.AddCard

namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem heightFn_fintypeMv2 (field133 : AndPowLe) (field116 : PowAddOne)
    (heightResidue : HeightResidueShort)
    (h6 : HoldsWithBoundIntCriterionCriterionBound) (wide : PredImpFintypeAdd) (fn242 : PredImpAdd)
    (predImp2 : PredImpZeroLt)
    (predImp : PredImpFintypeDen) (root : PredImpLeImp) (trace : PredImpLeImpImpLeImp)
    (predImp3 : PredImpLeImp2) (cover : MvPolynomialImpPred) (factPrime : FactPrimeImpFactPrimeImpPred)
    (field117 : Arithmetic2.AbcSetup.HoldsWithBound IntCriterion (Assembly.criterionBound
        Assembly.liftBound))
    (pass : PowLeAnd NSOneLeOne.mulAddOne10)
    (clear : NSAlgAlgEq.FactPrimeField28) (elim : AuxPoly.FactPrimeFieldCharPDef) (lifts :
        NSAddCardAdd.MvPolynomialIdealMvPolynomial)
    (a : ℕ) : Le2 (heightFn a 7) (FintypeMvPolynomialUnit5 a) :=
  heightFn_fintypeMv ⟨field133, field116, heightResidue, h6, wide, fn242, predImp2, predImp, root,
    trace, predImp3, cover, factPrime, predImp5, fintypeMv,
    imp10, impFintype10, predImp13, factPrime135,
    fintypeMv5, predImp_fintypeMv2, predImp8⟩
    field117 pass clear elim lifts a

end ExplicitBounds2.NS393.Zero4
