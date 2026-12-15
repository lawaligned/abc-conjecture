import Arithmetic.ExplicitBounds.Zero.HoldsWithBoundIntCriterionCriterionBound
import Arithmetic.ExplicitBounds.Zero.Height
import Arithmetic.ExplicitBounds.Zero.FieldNumberFieldField
import Arithmetic.V.EffectiveForm.Tangent
import Arithmetic.ExplicitBounds.NSAddCardAdd.PairFinImp
import Arithmetic.AbcStatement.Tower

namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm

structure HeightRootKernel : Prop where
  field133 : AndPowLe
  height : PredImpStructure Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize
  root : PredImpStructure Arithmetic2.V.EffectiveForm.Lang.FieldNumberFieldFintypeImpPolynomial
  kernel : PredImpStructure FieldFintypeImp
  inverse : PredImpStructure FieldImpPolynomial
  parameters : PredImpFieldFintype
  factor : PredImpFieldNumberImpFieldNumber
  generator : PredImpFieldNumberImpFieldChar
  model : FieldCharImpFieldCharImpCommRing

variable (s : HeightRootKernel) (a : ℕ)
include s

theorem heightFn_add_one {P : (ℕ → ℕ) → Prop} (h : PredImpStructure P) (j : ℕ) : P (heightFn a (j + 1)) :=
  h a _ _ (pred_heightFn s.field133 j.succ_pos)

theorem fieldChar_heightFn_add (j : ℕ) : FieldCharZeroAlgebra a (heightFn a (j + 2)) :=
  s.parameters a _ _ (pred_heightFn (i := 1) s.field133 (by omega)) (heightFn_add_one s a s.kernel 0)

theorem fieldNumber_heightFn : FieldNumberFieldField a (heightFn a 3) :=
  s.generator a _ _ (pred_heightFn (i := 2) s.field133) (heightFn_add_one s a s.height 1)
      (fieldChar_heightFn_add s a 0)
    (s.factor a _ _ (pred_heightFn (i := 1) s.field133) (heightFn_add_one s a s.root 0)
        (heightFn_add_one s a s.height 0))

theorem aux473 (lift : NSAlgOfSize.NSAndJumpOne.FieldCharZeroFieldCharZeroFintype)
    (free : ExplicitBounds2.MvPolynomialFinPolynomial.FieldCharZeroIntermediateFieldImpMem)
    (covers : ExplicitBounds2.MvPolynomialFinPolynomial.CommRingMvPolynomialPolynomial) : Le2 (heightFn a 4) (FieldNumberFieldFintype a) := fun _ h =>
  s.model lift free covers a _ _ (aux479 s.field133 h) (heightFn_add_one s a s.height 2)
      (fieldChar_heightFn_add s a 1)
    (fieldNumber_heightFn s a) (heightFn_add_one s a s.inverse 2)

end ExplicitBounds2.NS393.Zero4
