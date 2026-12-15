import Arithmetic.DimCount.PowMulHarmonicSub
import Arithmetic.DimCount.AuxConsFinAdd
import Arithmetic.DimCount.SumOfRealExpSub
import Arithmetic.DimCount.ZeroLeMulExp
import Arithmetic.DimCount.ExpSubLogDiv
import Arithmetic.DimCount.FactPrime3
import Arithmetic.DimCount.FactPrime
import Arithmetic.DimCount.FactPrimeField.SumEqGtMonomialOne
import Arithmetic.DimCount.NSAevalOneEq.FactPrime
import Arithmetic.DimCount.FactPrime4
import Arithmetic.DimCount.FactPrime2
import Arithmetic.DimCount.FactPrimeAuxDegree

namespace Arithmetic2.DimCount

private theorem factPrime_and_factPrime_factPrime :
    FactPrimeFieldCharPZero ∧ (AuxPoly.FactPrimeFieldCharPDef → FactPrimeTheoremMono 4 powSubDefNParamEq auxDegreePowSubNParam) :=
  factPrime_and_factPrime leImp11 leImp17 leImp8 leImp25 leImp19 factPrime65 factPrime58
    leImp23 factPrime3 factPrime59 factPrime73 leImp20

theorem aux455 : FactPrimeFieldCharPZero :=
  factPrime_and_factPrime_factPrime.1

theorem factPrime_powSub_auxDegree : AuxPoly.FactPrimeFieldCharPDef → FactPrimeTheoremMono 4 powSubDefNParamEq auxDegreePowSubNParam :=
  factPrime_and_factPrime_factPrime.2

end Arithmetic2.DimCount
