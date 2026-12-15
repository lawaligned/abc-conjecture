import Arithmetic.ExplicitBounds.NSAddLePow.SumEvalPderiv
import Arithmetic.ExplicitBounds.NSAddLePow.Regular
import Arithmetic.ExplicitBounds.Zero.HoldsWithBoundIntCriterionCriterionBound

namespace ExplicitBounds2.NS393.NSAddLePow
open Arithmetic2 Arithmetic2.V NS393.Zero4 Arithmetic2.V.EffectiveForm

structure ChoiceSectionsModel : Prop where
  fieldAbsolute : FieldAbsoluteValueMatrix
  field114 : FieldMatrixFinImpFin
  choice : FieldAbsoluteImpFieldMatrix
  sections : FactPrimeImpFieldMatrix
  model : MvPolynomialImpAndPow
  gate : AndPowImpFintypeDecidable

theorem heightFn_fintypeDecidable (s : ChoiceSectionsModel) (span : NSCommRingFin.FactPrimeField17) (bounded : MvPolynomialLeImp)
    (field133 : AndPowLe)
    (aux : FactPrimeField5) (f3 : FactPrimeField6) (tensor : FactPrimeField4) {a : ℕ}
    (point : FieldNumberFieldFintype a (heightFn a 6)) (formula : FintypeMvPolynomialUnit5 a (heightFn a 7)) :
        Le2 (heightFn a 8) (FintypeDecidableEqFintypeImpFinImp a) :=
  fun _ h => s.gate field133 (s.choice s.fieldAbsolute s.field114)
      (s.sections span s.field114 aux f3 tensor) a _ _
    (aux479 field133 h) (s.model bounded field133 a _ _ (aux479 field133 fun _ => le_rfl) point) formula

structure IntegerSimpleRelation : Prop where
  integer : FinImpZero2
  fn84 : AndPowImpFinImp
  simple : FinImpStruct2
  field136 : FieldPolynomialPowerSeries
  relation : FinImpPolynomial
  height : FieldNumberFieldMvPolynomialFinFinrank
  mono : FintypeDecidableEqImpMatrixLe
  fieldPolynomial : FieldPolynomialImpFinImp
  field12 : FinImpStructFinImp
  step : FinImpImpFinImp
  finImp : FinImpMulAddImp
  bound : LeTower2Add

theorem sharpInequalityAt_one_div_add (s : IntegerSimpleRelation) (field133 : AndPowLe) (gate : ∀ a, FintypeDecidableEqFintypeImpFinImp a (heightFn a 8))
    (symbols : ExistsFinImpMvPolynomialFin)
    (hD : NSEq.FinImpStructAddOne NSEq.FinImpStructAddOne.mulAddMulAddAddMul) (eqGt5 : NSEq.FieldNumberFieldFinrank30
        NSEq.mulAddOneTheoremField) (hM : NSEq.FinImpStructLeImp) :
    (∀ d n : ℕ, AbcStatement2.SharpInequalityAt d (1 / (n + 1)) (fn285 d n)) ∧ AbcStatement2.SharpInequalityAtOneDiv :=
  have main := s.finImp hD eqGt5 hM (s.step s.simple
    (s.fieldPolynomial s.field136 s.relation) s.field12 s.height s.mono symbols (s.fn84 field133 s.integer gate))
  ⟨main, fun d n F _ _ hF x h0 h1 => (main d n F hF x h0 h1).trans
      (add_le_add le_rfl (Nat.cast_le.2 (s.bound d n)))⟩

end ExplicitBounds2.NS393.NSAddLePow
