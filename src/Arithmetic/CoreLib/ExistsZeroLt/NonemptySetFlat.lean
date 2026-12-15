module

public import Arithmetic.CoreLib.Lemmas3
public import Arithmetic.CoreLib.NSAbsSumMem.MemEqNormNumTheorem
public import Arithmetic.CoreLib.Flat.LeHalfPerimeter

@[expose] public section

open Finset Filter Topology

namespace CoreLib

theorem ExistsZeroLt.nonempty_setFlat (h : ExistsZeroLt) : Nonempty SetFlatClosed :=
  ExistsFlatStruct.nonempty_setFlat h.existsImp_memEq.aux38

end CoreLib
