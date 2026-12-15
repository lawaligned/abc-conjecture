module

public import Arithmetic.CoreLib.DegreeFn.DataFinStructMul
import Arithmetic.CoreLib.NSDef.DistPushforwardEqOneNamespaceOnePowLeMul

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace DegreeFn
variable {A : GlobalSystem} (d : DegreeFn A)

theorem dataFin9 : ∀ᶠ C in atTop, d.DataFinIsCoprimeOneImpRangeStep C := by
  obtain ⟨C₀, h₀, fn231⟩ := ((eventually_ge_atTop 0).and d.dataFin12).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨GlobalSystem.rangeStep_mass E.toData2 E.fin (NSDef3.one_ne_zero3 ℚ hp), NSDef3.dist_pushforwardEq_oneNamespace_one_pow_le_mul d E h₀ fn231 hC hp⟩

end DegreeFn
end CoreLib
