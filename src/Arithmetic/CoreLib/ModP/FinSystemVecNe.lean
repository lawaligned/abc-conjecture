module

public import Arithmetic.CoreLib.ModP.SupportedInImageEqGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

structure FinSystemVecNe (D : ImpGeZeroImpOmega W) (η l : ℝ) (G : OmegaImpZMod W j) where
  T : FinSystemZeroFbar (theoremUnitEq W j) (one8 G)
  Z : FinSystemZeroFbarMassTotalOf p T.N
  vecNeZero : ∀ d : Vec p, d ≠ 0 → Z.F 1 d = T.low (one9 G (Submodule.span (ZMod p) {d}))
  isFinCovecImpOne : ∀ φ, IsFinCovec p φ → Z.H 1 φ = T.eq53.unit2 (existsLeImp D η l G φ)

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}
namespace FinSystemVecNe
variable (O : FinSystemVecNe D η l G)
abbrev eq53 (u : W.M.F) : O.T.N.F := O.T.eq53.unit2 u
abbrev G' (a : VecPow p j) : O.T.N.F := O.eq53 (G.up (j + 1) (linFormEvensAbbrev a))
def lowEqGt (g : fn85 p j) (i : ℕ) : O.T.N.F := O.T.low fun d => bigSumEqGt G g ((Finset.range d).erase i)
end FinSystemVecNe

end CoreLib.ModP
