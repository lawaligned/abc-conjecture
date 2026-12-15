import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa2
section

namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
def kappa38Kappa37Def (f3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ f4 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (f5 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  kappa38 (kappa37 f3 C₃ f4) C₃ C₇ Cₛ f5

def factorialMulKappaKappaTheorem (f3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ f4 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (f5 f6 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  factorialMulAdd (kappa38Kappa37Def f3 C₃ f4 C₇ Cₛ f5) f6

theorem leImp_kappaKappa {f3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ f4 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {f5 : ℕ → ℕ}
    (hH : LeImpField3 f3) (i1 : ImpLeImpImp3) (i2 : ImpFieldNumberImp3) (h₁ :
        FieldNumberFieldFin3) (h₃ : FieldNumberFieldFinrank21 C₃)
    (h₄ : FieldNumberFieldFinrank15 f4) (hCB : CommRingMatrixFin) (f7 : FieldAbsoluteValueMatrix2) (f8 :
        FieldAbsoluteValueAdd)
    (f9 : FieldNumberFieldLt) (h₇ : FieldNumberFieldFinrank13 C₇) (f10 : FieldNumberFieldFin9) (hN :
        FieldNumberFieldSubmoduleFinImp) (hS : FieldNumberFieldFinrank6 Cₛ)
    (hP : FieldNumberFieldFinrank11 f5) : LeImpFieldNumber2 (kappa38Kappa37Def f3 C₃ f4 C₇ Cₛ f5) :=
  i2 _ C₃ C₇ Cₛ f5 h₁ h₃ h₇ f10 hN hS hP (i1 f3 C₃ f4 hH h₃ h₄ hCB f7 f8 f9)

theorem leImp_factorialMul {f3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ f4 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {f5 f6 : ℕ → ℕ}
    (hH : LeImpField3 f3) (i1 : ImpLeImpImp3) (i2 : ImpFieldNumberImp3) (h₁ :
        FieldNumberFieldFin3) (h₃ : FieldNumberFieldFinrank21 C₃)
    (h₄ : FieldNumberFieldFinrank15 f4) (hCB : CommRingMatrixFin) (f7 : FieldAbsoluteValueMatrix2) (f8 :
        FieldAbsoluteValueAdd)
    (f9 : FieldNumberFieldLt) (h₇ : FieldNumberFieldFinrank13 C₇) (f10 : FieldNumberFieldFin9) (hN :
        FieldNumberFieldSubmoduleFinImp) (hS : FieldNumberFieldFinrank6 Cₛ)
    (hP : FieldNumberFieldFinrank11 f5) (hQ : ImpLeImpImpFieldNumberImp) (hG : FieldNumberFieldFinrank5 f6) (hB :
        FieldNumberFieldFieldNumberFieldRingHom)
    (hGH : FieldNumberFieldEquiv) (hT : FieldNumberFieldFinImpFin) : LeImpFieldNumber5 (factorialMulKappaKappaTheorem f3 C₃ f4 C₇ Cₛ f5
        f6) :=
  hQ _ f6 (leImp_kappaKappa hH i1 i2 h₁ h₃ h₄ hCB f7 f8 f9 h₇ f10 hN hS hP) hG hB hGH hT

end ExplicitBounds2.SubspaceTheorem2
