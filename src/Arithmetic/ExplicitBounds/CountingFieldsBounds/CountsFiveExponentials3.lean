import Arithmetic.ExplicitBounds.CountingFieldsBounds.Lemmas3
import Arithmetic.ExplicitBounds.CountingFieldsBounds.ImpFieldNumberImpFieldCharImp
import Arithmetic.ExplicitBounds.CountingFieldsBounds.ImpFieldNumberImpFieldNumberImp
import Arithmetic.Variants.ExplicitInequalities.ImpComputable
import Arithmetic.CountingFields.TorsionBound
import Arithmetic.ExplicitBounds.CountingFieldsBounds.Lemmas2
import Arithmetic.ExplicitBounds.CountingFieldsBounds.ImpUnramified
import Arithmetic.ExplicitBounds.CountingFieldsBounds.ImpDiscriminant
import Arithmetic.ExplicitBounds.CountingFieldsBounds.ImpSubfields
import Arithmetic.ExplicitBounds.CountingFieldsBounds.FinrankRestrictScalarsOneEq
import Arithmetic.ExplicitBounds.CountingFieldsBounds.Lemmas
import Arithmetic.ExplicitBounds.CountingFieldsBounds.ExpLePow
import Arithmetic.ExplicitBounds.NSFieldNumberField.FieldNumber7
import Arithmetic.ExplicitBounds.NSFieldNumberField.FieldNumber4
import Arithmetic.ExplicitBounds.NSFieldNumberField.FieldNumber6
import Arithmetic.ExplicitBounds.NSFieldNumberField.FieldNumber
import Arithmetic.ExplicitBounds.NSFieldNumberField.FieldNumber3
import Arithmetic.ExplicitBounds.NSFieldNumberField.FieldChar

section

namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 Arithmetic2.Variants2.ExplicitInequalities2.Torsion2 CountingFieldsBounds2.NSFieldNumberField2

theorem countsFiveExponentials2_4 (k : RadicalDiscriminantGenerated) (count : NSFieldNumberField2.FinAddOne2 tower2PowMul) :
    CountsFiveExponentials2 := by
  have core := NSFieldNumberField2.impField2 _ NSFieldNumberField.NSFieldCharZero.fieldNumber44
      (NSFieldNumberField2.impField4 NSFieldNumberField2.mulAddOneAddOne _ k.discriminant k.generated count)
  have h : UnramifiedOutsideWith2 fiveExponentialsConstant2 := fun d g m hm =>
    NSZeroLtImp.atMost2_2 (core d g m hm) subset_rfl
        (CountingFieldsBounds2.mul_pow_pow (powAdd2.1 d g) (Nat.cast_nonneg m) _)
  exact ⟨h, NSFieldNumberField2.impUnramified _ h, NSFieldNumberField2.impDiscriminant _
      (NSFieldNumberField2.impUnramified _ h),
    NSFieldNumberField2.impSubfields _ (NSFieldNumberField.NSFieldCharZero.fieldNumber32
        NSFieldNumberField.NSFieldCharZero.fieldNumber7 NSFieldNumberField.NSFieldCharZero.fieldNumber19) h,
            fun d l g hl K _ _ hK =>
      (NSFieldNumberField2.impZero _ (NSFieldNumberField2.impField6 _
          NSFieldNumberField.NSFieldCharZero.fieldNumber12 NSFieldNumberField.NSFieldCharZero.fieldChar7 h) d
              l g hl K hK).trans
        (CountingFieldsBounds2.mul_pow_pow (powAdd2.2 d l g) (abs_nonneg _) _)⟩

theorem countsFiveExponentials2_2 (k : RadicalDiscriminantGenerated) (s : Struct68) (fn84 : NS393.NSAddLePow.ZeroLtImpLePow) :
    CountsFiveExponentials2 :=
  have mvPolynomial := s.mvPolynomial k.field133 k.short
      (s.frames s.cut (s.step s.field12 (s.mul2 k.fn268) k.mono s.height fn84))
  have linear := s.linear k.field133 (s.speed k.field133 k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.mvPolynomial2 k.field133 (k.roots.roots k.field133)))
  countsFiveExponentials2_4 k (finAdd2 k.finAdd linear
    (s.field120 k.roots.struct2 k.roots.fn12 k.roots.split
    (s.integral k.field161 k.radical k.roots.struct2 k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.field133 mvPolynomial s.fintypeImp4)))

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
