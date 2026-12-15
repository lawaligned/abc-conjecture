module

public import Arithmetic.CoreLib.Counting.False2
public import Arithmetic.CoreLib.NSAbsSumMem.NotExistsFlatMemEq

@[expose] public section

namespace CoreLib.Counting

theorem existsZero4 : ExistsZeroLt :=
  Classical.byContradiction fun h => false9 (NSAbsSumMem.zeroLt32 h) (NSAbsSumMem.existsGe2 h)

end CoreLib.Counting
