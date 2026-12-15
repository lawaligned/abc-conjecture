module

public import Arithmetic.CoreLib.ModP.DivZLinFormAbsEqOne
public import Arithmetic.CoreLib.ModP.SmulAbsInftyTheorem
import Arithmetic.CoreLib.ModP.ZeroEqEqGtSpan

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}
theorem nonempty_finSystem4 (h : Struct39 p η l) (hG : And3 D η l j G) : Nonempty (FinSystemVecNe D η l G) := by
  obtain ⟨T⟩ := nonempty_finSystem2 W.mass (theoremUnitEq W j) (one8 G) fun g => (theoremUnit_unit_one_eq h hG g).mono fun _ hd => hd.1
  obtain ⟨Z, hF, hH⟩ := (NSDependsOnRV.zeroEq_eq_gt_span T h hG).aux204 T.mass
  exact ⟨T, Z, hF, hH⟩

end CoreLib.ModP
