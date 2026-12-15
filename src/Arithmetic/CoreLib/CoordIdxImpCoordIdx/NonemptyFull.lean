module

public import Arithmetic.CoreLib.CoordIdxImpCoordIdx.FintypeDecidable
public import Arithmetic.CoreLib.Power2EqEqPower2Sigma

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

theorem CoordIdxImpCoordIdx.nonempty_full (P : CoordIdxImpCoordIdx) : Nonempty Full := by
  obtain ⟨W, hW, pow⟩ := finImp_of_exists
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.fintypeDecidable40 W (hyperfilter ℕ)
  have h := hl.structUnit h𝒰 hW
  obtain ⟨M, F, r, gen⟩ := h.eq103 plusImp_isTame_varPath_imp
  exact ⟨⟨⟨J, Δ, M, F, h, r, gen, hl.aux5 h𝒰 hW r, hl.add h𝒰 hW r, hl.lift h𝒰 hW r, hl.aux67 h𝒰 hW r⟩,
    hl.eq_eq6 h𝒰 hW r, (pow P _ J Δ h𝒰 hl).1, (pow P _ J Δ h𝒰 hl).2⟩⟩

end CoreLib
