import Arithmetic.AbcStatement.Radical
import Arithmetic.AbcStatement.Pair.SumHeightOneSpectrumExists

namespace ExplicitBounds2

open AbcStatement2

theorem pairFin (h : PairFinImp2) : PairFinImpExistsFinImp :=
  fun P m k N f hf d ε hε =>
    let ⟨U, hU⟩ := h P m k N f hf ε hε
    let ⟨C, hC⟩ := hU d
    ⟨U, C, hC⟩

end ExplicitBounds2
