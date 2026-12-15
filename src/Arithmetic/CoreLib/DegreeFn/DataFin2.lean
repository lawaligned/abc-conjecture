module

public import Arithmetic.CoreLib.DegreeFn.DataFinStructMul
import Arithmetic.CoreLib.NSAuxTruncLe.PadicValIntMulMassSub
import Arithmetic.CoreLib.NSAuxTruncLe.SumMemRangeMulEqAdd

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace DegreeFn
variable {A : GlobalSystem} (d : DegreeFn A)

theorem dataFin14 : ∀ᶠ C in atTop, d.DataFinZeroOne C := by
  obtain ⟨C₀, hC₀⟩ := d.dataFin12.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨NSAuxTruncLe.sumMemRangeMulEqAdd E, NSAuxTruncLe.zero_le_sumMem7 E, NSAuxTruncLe.sum_mem_sumMem_mul d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => NSAuxTruncLe.padicValInt_mul_mass_sub d E ℓ h₀ hu hoff fin hz⟩

end DegreeFn
end CoreLib
