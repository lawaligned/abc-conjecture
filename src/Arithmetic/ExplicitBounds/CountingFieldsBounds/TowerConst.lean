import Arithmetic.ExplicitBounds.CountingFieldsBounds.FintypeDecidable
import Arithmetic.ExplicitBounds.CountingFieldsBounds.Variants
import Arithmetic.ExplicitBounds.CountingFieldsBounds.ExistsFinite
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FintypeImp3
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FintypeFin
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FintypeDecidable2
import Arithmetic.ExplicitBounds.CountingFieldsBounds.MvPolynomial3
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FinsetZero2
import Arithmetic.ExplicitBounds.CountingFieldsBounds.Lemmas5
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FintypeImp2
import Arithmetic.ExplicitBounds.CountingFieldsBounds.MvPolynomial5
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FinsetZero
import Arithmetic.ExplicitBounds.CountingFieldsBounds.MvPolynomial
import Arithmetic.ExplicitBounds.CountingFieldsBounds.MvPolynomial2
import Arithmetic.ExplicitBounds.CountingFieldsBounds.MvPolynomial8
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FieldNumber
import Arithmetic.ExplicitBounds.CountingFieldsBounds.AevalSumMulEq
import Arithmetic.ExplicitBounds.CountingFieldsBounds.Lemmas4
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FieldNumber2
import Arithmetic.ExplicitBounds.CountingFieldsBounds.AllCountsWith
import Arithmetic.ExplicitBounds.NSFieldNumberField.FieldNumber5
import Arithmetic.ExplicitBounds.NSFieldNumberField.FieldNumber2
import Arithmetic.ExplicitBounds.CountingFieldsBounds.SumRenameInl
import Arithmetic.ExplicitBounds.CountingFieldsBounds.CommRing
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FieldFintype
import Arithmetic.ExplicitBounds.CountingFieldsBounds.MvPolynomial6
import Arithmetic.ExplicitBounds.CountingFieldsBounds.ProdSubEvalEq
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FieldFintype2
import Arithmetic.ExplicitBounds.CountingFieldsBounds.MvPolynomial7
import Arithmetic.ExplicitBounds.CountingFieldsBounds.AevalEqEvalCastRingHom
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FieldAbsolute
import Arithmetic.ExplicitBounds.CountingFieldsBounds.PolynomialFin
import Arithmetic.ExplicitBounds.CountingFieldsBounds.IsIntegral
import Arithmetic.ExplicitBounds.CountingFieldsBounds.IntegralAt
import Arithmetic.ExplicitBounds.CountingFieldsBounds.StructFactorial
import Arithmetic.ExplicitBounds.CountingFieldsBounds.PrimrecEqGtPow
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FintypeImp
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FieldNumber3
import Arithmetic.ExplicitBounds.CountingFieldsBounds.MinpolyZeroCoeffEq
import Arithmetic.ExplicitBounds.CountingFieldsBounds.ExistsFinite2
import Arithmetic.ExplicitBounds.NSFieldCharZero.FamEq
import Arithmetic.ExplicitBounds.NSFieldCharZero.FieldNumber
import Arithmetic.ExplicitBounds.NSFieldCharZero.ExistsFinite

namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm

def towerConst2 (g : ℕ) : ℕ := AbcStatement2.tower2 6 ((g + 2) ^ 27)

theorem primrec_tower2 (h : ℕ) : Primrec (AbcStatement2.tower2 h) := by
  induction h with
  | zero => exact Primrec.id
  | succ h ih => exact NSZeroLtImp.primrec₂_eq_gt_pow.comp (Primrec.const 2) ih

theorem computable_towerConst2 : Computable towerConst2 :=
  ((primrec_tower2 6).comp (NSZeroLtImp.primrec₂_eq_gt_pow.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 27))).to_comp

theorem fintypeDecidable16 : NS393.NSAddLePow.FintypeDecidableEqImpMatrixLe := by
  rintro σ ι ι' _ _ f x V G G' hG ⟨S, o, o', h₀, h₁, h₂⟩
  refine ⟨S, o, o', h₀, hG.trans h₁, fun C hC => ⟨fun q hq => (h₂ C hC).1 q fun a => ?_,
    fun h => (h₂ C hC).2 fun a l => h a (f l)⟩⟩
  obtain ⟨c, hc, hl⟩ := hq a
  exact ⟨c, hc, fun l => hl (f l)⟩

open NSCommRingFintype in
theorem aux15 (field133 : MvPolynomialLeImp) : RadicalDiscriminantGenerated :=
  ⟨field133, NSFieldCharZero2.NSExistsFiniteImp.existsFinite2, NSFieldCharZero2.LabelledNetwork.fieldNumber17,
    NSFieldNumberField.fieldNumber18, NSFieldNumberField.fieldNumber24,
    CountingFieldsBounds2.fieldNumber60, CountingFieldsBounds2.finAdd3,
    CountingFieldsBounds2.existsFinite3 NSFieldCharZero2.NSExistsFiniteImp.existsFinite2 NSFieldCharZero2.NSFamEqElim.famEq
      CountingFieldsBounds2.fintypeImp10,
    ⟨zeroLt30, mvPolynomial15, commRing18, fieldFintype5, fieldAbsolute4, fieldFintype3,
      fieldAbsolute8, polynomialFin, isIntegral11, mvPolynomial20, mvPolynomial21, mvPolynomial19,
      mvPolynomial17, mvPolynomial16⟩,
    fintypeDecidable16⟩

theorem fn242 : Struct68 :=
  ⟨fintypeDecidable39, fintypeFin, existsFinite, fintypeImp16, fintypeFin3, fintypeDecidable17, mvPolynomial_prj,
    finsetZero2, fintypeImp4, fintypeImp24, mvPolynomial13, finsetZero, mvPolynomial24,
    mvPolynomial14, mvPolynomial8, fieldNumber61, zeroLt28, finAdd4,
    fieldNumber28, zeroLt33⟩

theorem fintypeImp40 (fn84 : NS393.NSAddLePow.ZeroLtImpLePow) : FintypeImpMvPolynomialFinCard :=
  fintypeDecidable17 fintypeDecidable39 (fintypeFin3 fintypeFin
    (existsFinite NSFieldCharZero2.NSExistsFiniteImp.existsFinite2) fintypeDecidable16 fintypeImp16 fn84)

theorem allCountsWith2_towerConst2 (field133 : MvPolynomialLeImp) (fn84 : NS393.NSAddLePow.ZeroLtImpLePow) :
    CountingFieldsBounds2.AllCountsWith2 towerConst2 :=
  allCounts (aux15 field133) fn242 fn84

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
