module

public import Arithmetic.CoreLib.Networks.ZeroImpSubUnitImp
import Arithmetic.CoreLib.Networks.NonemptyZeroImp2
import Arithmetic.CoreLib.Networks.NonemptyZeroImp

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

theorem FintypeImpMatrix.nonempty_zeroImp5 {C R : Type} [Preorder C] [Preorder R] (r : FintypeImpMatrix C R) : Nonempty (ZeroImpSubUnitImp r) :=
  NSColNeZero.nonempty_zeroImp r fun _ _ => NSColNeZero.nonempty_zeroImp4 _

end CoreLib.Networks
