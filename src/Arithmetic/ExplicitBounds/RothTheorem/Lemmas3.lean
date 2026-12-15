import Arithmetic.ExplicitBounds.RothTheorem.IntCriterionFinUnitFin
import Arithmetic.ExplicitBounds.RothTheorem.MvPolynomial2
import Arithmetic.ExplicitBounds.RothTheorem.FactPrime5
import Arithmetic.ExplicitBounds.RothTheorem.FactPrime6
import Arithmetic.ExplicitBounds.RothTheorem.FactPrime3
import Arithmetic.ExplicitBounds.RothTheorem.FactPrime8
import Arithmetic.ExplicitBounds.RothTheorem.FieldMv
import Arithmetic.ExplicitBounds.RothTheorem.FactPrime9
import Arithmetic.ExplicitBounds.RothTheorem.FactPrime4
import Arithmetic.ExplicitBounds.RothTheorem.MvPolynomial
import Arithmetic.ExplicitBounds.RothTheorem.LamOne
import Arithmetic.ExplicitBounds.RothTheorem.Lemmas2
import Arithmetic.ExplicitBounds.RothTheorem.Lemmas
import Arithmetic.ExplicitBounds.RothTheorem.MulOneAddLog
import Arithmetic.ExplicitBounds.RothTheorem.ImpComputableImpComputableEq
import Arithmetic.ExplicitBounds.RothTheorem.LeAndMulLogAddDiv
import Arithmetic.ExplicitBounds.FintypeCardPowAdd

namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2

theorem leImp_mulAdd_leAnd3 : LeImpLe mulAddPowAdd LeAndMul :=
  leImp_mulAdd_leAnd2 leImp18 lamOne
      mvPolynomial23 mvPolynomial4
    factPrime25 factPrime69 factPrime139 factPrime44
    fieldMv factPrime52 factPrime80

theorem leImp_addMul_defLe2 {B : ℕ → ℕ} (hB : FintypeCardLe2 B) : LeImpPolynomialNat (addMulMulLog (defLeImpImp
    B)) :=
  leImp_addMul_defLe hB leImp_mulAdd_leAnd3 leImp16 leImp31
    impLe

theorem existsImp36 {B : ℕ → ℕ} (hB : FintypeCardLe2 B) (arg3 : Computable B) : ExistsImpComputable7 :=
  existsImp28 hB arg3 impComputable2 leImp_mulAdd_leAnd3 leImp16
    leImp31 impLe

theorem leImp_addMul_defLe_powAdd : LeImpPolynomialNat (addMulMulLog (defLeImpImp powAddPow)) :=
  leImp_addMul_defLe2 fintypeCard_powAdd

theorem existsImp18 : ExistsImpComputable7 :=
  existsImp36 fintypeCard_powAdd primrec_powAdd.to_comp

theorem leImp15 : LeImpZero5 := leImp leImp_addMul_defLe_powAdd

end ExplicitBounds2.RothTheorem2
