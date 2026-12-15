import Arithmetic.ExplicitBounds.Zero.PredImpLeImpImpFintypeMv
import Arithmetic.ExplicitBounds.Zero.VarTEqGt
import Arithmetic.Assembly.Bounds
import Arithmetic.AuxPoly.Defs
import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEqFinrankEq

namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm

def HoldsWithBoundIntCriterionCriterionBound : Prop := Arithmetic2.AbcSetup.HoldsWithBound IntCriterion
    (Assembly.criterionBound Assembly.liftBound) →
  PowLeAnd NSOneLeOne.mulAddOne10 → PredImpStructure FintypeAddCardAddCard

def FactPrimeImpFactPrimeImpPred : Prop :=
  NSAlgAlgEq.FactPrimeField28 → AuxPoly.FactPrimeFieldCharPDef → ∀ a G G', Pred28 a G G' →
    AddLeImp a G'

def heightFn (a i : ℕ) : ℕ → ℕ := (addPowAdd a)^[9 ^ i]

variable {a i j : ℕ}

theorem aux479 (field133 : AndPowLe) {G : ℕ → ℕ} (h : ∀ b, heightFn a (i + 1) b ≤ G b) :
    Pred28 a (heightFn a i) G :=
  ((field133 a).2.2 _ (field133 a).1).2.2.2 i G h

theorem pred_heightFn (field133 : AndPowLe) (h : i < j := by norm_num) : Pred28 a (heightFn a i) (heightFn a j) :=
  aux479 field133 fun b => ((field133 a).2.2 _ (field133 a).1).1 _ _ b b
      (Nat.pow_le_pow_right (by norm_num) h) le_rfl

structure WideRootTrace : Prop where
  field133 : AndPowLe
  field116 : PowAddOne
  heightResidue : HeightResidueShort
  field117 : HoldsWithBoundIntCriterionCriterionBound
  wide : PredImpFintypeAdd
  fn242 : PredImpAdd
  predImp2 : PredImpZeroLt
  predImp : PredImpFintypeDen
  root : PredImpLeImp
  trace : PredImpLeImpImpLeImp
  predImp3 : PredImpLeImp2
  cover : MvPolynomialImpPred
  factPrime : FactPrimeImpFactPrimeImpPred
  fn63 : PredImpLeImpImpFintypeMv
  vanishing : FintypeMvPolynomialUnitCommRingImp
  components : Imp9
  one : ImpFintypeMvImp
  norm : PredImpFintypeMvImpFintypeMv
  taylor : FactPrimeImpPred
  family : FintypeMvImpPred
  predImpFintypeMv : PredImpStructure FintypeMvPolynomialUnit4
  formula : PredImpFintypeMv

theorem heightFn_fintypeMv (s : WideRootTrace)
    (field117 : Arithmetic2.AbcSetup.HoldsWithBound IntCriterion (Assembly.criterionBound Assembly.liftBound))
    (pass : PowLeAnd NSOneLeOne.mulAddOne10)
    (clear : NSAlgAlgEq.FactPrimeField28) (elim : AuxPoly.FactPrimeFieldCharPDef)
    (lifts : NSAddCardAdd.MvPolynomialIdealMvPolynomial)
    (a : ℕ) :
    Le2 (heightFn a 7) (FintypeMvPolynomialUnit5 a) := by
  have up : ∀ i j, i < j → Pred28 a (heightFn a i) (heightFn a j) := fun _ _ h => pred_heightFn s.field133 h
  have leaf : ∀ {P}, PredImpStructure P → ∀ j, P (heightFn a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have fn166 : ∀ b Q, heightFn a 2 (b + Q) ≤ (Q + 2) ^ heightFn a 2 b := fun b Q => by
    have := s.field116 a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.field117 field117 pass) 0)
  have st := s.fn242 a _ _ (up 2 3 (by norm_num)) fn166 wi (leaf s.heightResidue.algebra 1)
      (leaf s.heightResidue.short 1)
    (leaf s.heightResidue.predImpMvPolynomial 1)
  have x2 := s.predImp2 a _ _ (up 3 4 (by norm_num)) (leaf s.heightResidue.predImpZeroLt 2)
      (leaf s.heightResidue.predImpMvPolynomial 2) st
  have x3 := s.predImp a _ _ (up 4 5 (by norm_num)) x2 (leaf s.heightResidue.merge 3)
      (leaf s.heightResidue.field12 3)
    (leaf s.heightResidue.input 3) (leaf s.heightResidue.predImpMvPolynomial 3) (leaf s.heightResidue.height 3)
  have OneLtOne := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.predImp3 a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) OneLtOne)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.heightResidue.weights 4)
      (leaf s.heightResidue.base 4) de x3
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.fn63 a _ _ (up 1 3 (by norm_num)) OneLtOne)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.fn63 a _ _ (up 1 2 (by norm_num)) OneLtOne))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.heightResidue.fn93 0))
    (s.factPrime clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula a _ _ (aux479 s.field133 h) fa (leaf s.predImpFintypeMv 5) pr

end ExplicitBounds2.NS393.Zero4
