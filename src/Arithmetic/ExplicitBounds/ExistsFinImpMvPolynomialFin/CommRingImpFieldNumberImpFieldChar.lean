import Arithmetic.ExplicitBounds.NSAddLePow.SumEvalPderiv

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open Polynomial NumberField NS393.NSAddLePow

def FieldNumberFieldAbsoluteValue : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ),
  IsNonarchimedean w → ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
    (w' : AbsoluteValue L ℝ), IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

def CommRingImpFieldNumberImpFieldChar : Prop :=
  CommRingAlgebraCommRing → FieldNumberFieldFieldCharZeroIsAlgClosed → FieldCharZeroIsAlgClosed2 → FieldCharZeroIsAlgClosed → FieldNumberFieldAbsoluteValue → FieldNumberFieldAbsoluteValueFinImp

theorem commRing6 (hE : FieldNumberFieldAbsoluteValue) (hB : CommRingImpFieldNumberImpFieldChar) : CommRingImpFieldNumber2 :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
