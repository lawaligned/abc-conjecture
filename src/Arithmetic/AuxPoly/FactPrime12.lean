import Arithmetic.AuxPoly.FieldFintype
import Arithmetic.AuxPoly.LeAndFinrankLe
import Arithmetic.AuxPoly.FintypeComm
import Arithmetic.AuxPoly.FintypeField
import Arithmetic.AuxPoly.FieldFintype3
import Arithmetic.AuxPoly.FintypeComm2
import Arithmetic.AuxPoly.FieldFintype2
import Arithmetic.AuxPoly.FintypeImp
import Arithmetic.AuxPoly.FieldSet
import Arithmetic.AuxPoly.FintypeField2
import Arithmetic.AuxPoly.FactPrime6
import Arithmetic.AuxPoly.FactPrime5
import Arithmetic.AuxPoly.FintypeField3
import Arithmetic.AuxPoly.FactPrime2
import Arithmetic.AuxPoly.CommRing2
import Arithmetic.AuxPoly.CommRing
import Arithmetic.AuxPoly.FactPrime7
import Arithmetic.AuxPoly.FactPrime11
import Arithmetic.AuxPoly.FactPrime3
import Arithmetic.AuxPoly.NSAevalEqGt.MapRangeModZeroMod
import Arithmetic.AuxPoly.FactPrime9
import Arithmetic.AuxPoly.FactPrime4
import Arithmetic.AuxPoly.FactPrime13
import Arithmetic.AuxPoly.FactPrime8
import Arithmetic.AuxPoly.Lemmas
import Arithmetic.AuxPoly.FactPrime
import Arithmetic.AuxPoly.FactPrime10

noncomputable section
namespace Arithmetic2.AuxPoly

theorem factPrime_and_factPrime_factPrime : FactPrimeLt fn259 ∧ FactPrimeFieldCharPDef :=
  factPrime_and_factPrime
    fieldFintype2 pred19 fintypeComm3 fintypeField3 fieldSet fintypeField fieldFintype4 fintypeComm2 fieldFintype fintypeImp28
    factPrime54 factPrime60 fintypeField2 factPrime99 commRing9 commRing8 factPrime39 factPrime128 factPrime124 fn57
    factPrime56 factPrime63 factPrime43 factPrime121 imp11 factPrime50 factPrime16

theorem factPrime100 : FactPrimeLt fn259 := factPrime_and_factPrime_factPrime.1

theorem elim : FactPrimeFieldCharPDef := factPrime_and_factPrime_factPrime.2

end Arithmetic2.AuxPoly
