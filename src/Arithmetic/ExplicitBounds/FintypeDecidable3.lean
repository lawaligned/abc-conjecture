import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.FactPrime
import Arithmetic.ExplicitBounds.FintypeAdd2
import Arithmetic.ExplicitBounds.FintypeAdd
import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.FintypeComm

namespace ExplicitBounds2

theorem factPrime118 : NSEq.FactPrimeField :=
  NSEqGtTeichmuller.factPrime120

theorem fintypeDecidable50 : FintypeDecidableEqAddSubgroup :=
  ExplicitBounds2.fintypeAdd3 ExplicitBounds2.fintypeAdd2

theorem aux455 :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
      NSEq.FintypeCommRingAlgebra p K :=
  FactPrimeFieldCharPZero.fintypeComm

end ExplicitBounds2
