import Arithmetic.ExplicitBounds.Zero.HeightRootKernel
import Arithmetic.ExplicitBounds.Zero.FieldNumberFieldField
import Arithmetic.V.EffectiveForm.Tangent
import Arithmetic.ExplicitBounds.NSAddCardAdd.PairFinImp
import Arithmetic.AbcStatement.Tower
import Arithmetic.ExplicitBounds.NSAddLePow.ChoiceSectionsModel

namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem le268 (field133 : AndPowLe) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : heightFn a i b ≤
    heightFn a j b :=
  ((field133 a).2.2 _ (field133 a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem fintypeDecidable_heightFn (s : NS393.NSAddLePow.ChoiceSectionsModel) (span : NSCommRingFin.FactPrimeField17)
    (bounded : MvPolynomialLeImp) (field133 : AndPowLe)
    (aux : FactPrimeField5) (f3 : FactPrimeField6) (tensor : FactPrimeField4)
    (point : ∀ a, Le2 (heightFn a 4) (FieldNumberFieldFintype a))
    (formula : ∀ a, Le2 (heightFn a 7) (FintypeMvPolynomialUnit5 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : FintypeDecidableEqFintypeImpFinImp a (heightFn a i) :=
  NS393.NSAddLePow.heightFn_fintypeDecidable s span bounded field133 aux f3 tensor
      (point a _ (le268 field133 a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (le268 field133 a hi)

end ExplicitBounds2.NS393.Zero4
