import Arithmetic.ExplicitBounds.Zero.Lemmas6
import Arithmetic.ExplicitBounds.Zero.FactPrime20
import Arithmetic.ExplicitBounds.Zero.FactPrime16
import Arithmetic.ExplicitBounds.Zero.FactPrime17
import Arithmetic.ExplicitBounds.Zero.FactPrime18
import Arithmetic.ExplicitBounds.Zero.FactPrime12
import Arithmetic.ExplicitBounds.Zero.FactPrime24
import Arithmetic.ExplicitBounds.Zero.FactPrime6
import Arithmetic.ExplicitBounds.Zero.FactPrime3
import Arithmetic.ExplicitBounds.Zero.FactPrime8
import Arithmetic.ExplicitBounds.Zero.FactPrime21
import Arithmetic.ExplicitBounds.Zero.FactPrime
import Arithmetic.ExplicitBounds.Zero.FactPrime15
import Arithmetic.ExplicitBounds.Zero.FactPrime4
import Arithmetic.ExplicitBounds.Zero.CommRing
import Arithmetic.ExplicitBounds.NSEq.CommRing2
import Arithmetic.ExplicitBounds.NSEq.CommRing3
import Arithmetic.ExplicitBounds.NSEq.CommRing4
import Arithmetic.ExplicitBounds.NSEq.CommRing

section

namespace ExplicitBounds2.NS393.Zero4

theorem andPow4 : AndPowLe := andPow2

theorem factPrime151 : FactPrimeENNReal := factPrime85

theorem factPrime149 : FactPrimeZero :=
  factPrime82 mulPow3 factPrime151

theorem factPrime150 : FactPrimeField14 := factPrime5

theorem factPrime152 : FactPrimeField5 :=
  factPrime137
    (fun p _ K _ _ => ⟨commRing12 p K,
      NSEq.commRing3 p K NSEq.fn62,
      NSEq.commRing19 p K (NSEq.commRing p) NSEq.fn62,
      NSEq.commRing13 p K (NSEq.commRing p) NSEq.fn62⟩)
    factPrime149 factPrime150

theorem factPrime155 : FactPrimeField26 := factPrime41

theorem factPrime156 : FactPrimeCommRingCharPFintype := factPrime24

theorem factPrime158 : FactPrimeField7 := factPrime48 factPrime156

theorem factPrime157 : FactPrimeField6 := factPrime101 factPrime158

theorem field115 : FactPrimeField18 := factPrime22 factPrime156 factPrime155

theorem factPrime159 : FactPrimeFieldCharPField := factPrime119 factPrime156 factPrime155 factPrime158

theorem factPrime154 : FactPrimeCommRingAlgFin := factPrime23

theorem factPrime147 : FactPrimeField23 := factPrime49 factPrime156 factPrime155

theorem factPrime126 : FactPrimeField4 :=
  factPrime70 field115 factPrime159 factPrime154 factPrime147

end ExplicitBounds2.NS393.Zero4
