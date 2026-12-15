module

public import Arithmetic.CoreLib.ModularVal.ZeroLeRel

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

@[ext] structure RFiltration (L : Type*) [ValLattice L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrableOnEqGtMulStep : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integrableOnEqGtMulTotalOf : IntegrableOn (fun a => a * (totalOf L - val (step a))) (Set.Iio 0)

structure AntiAntitoneStep {L : Type*} [ValLattice L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrableOnEqGtMulStep : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integrableOnEqGtMulTotalOf : IntegrableOn (fun a => a * (totalOf L - val (step a))) (Set.Iio 0)

namespace RFiltration
variable {L : Type*} [ValLattice L]
@[reducible] def ofData (s : ℝ → L) (h : AntiAntitoneStep s) : RFiltration L := ⟨s, h.anti, h.left, h.top, h.bot, h.integrableOnEqGtMulStep, h.integrableOnEqGtMulTotalOf⟩
theorem antiAntitone_step (x : RFiltration L) : AntiAntitoneStep x.step := ⟨x.anti, x.left, x.top, x.bot, x.integrableOnEqGtMulStep, x.integrableOnEqGtMulTotalOf⟩
def fn87 (x y : RFiltration L) (r : ℝ) : ℝ := ∫ a, ModularVal.rel (x.step a) (y.step (a - r))
def sqrtMulIntegral (x y : RFiltration L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (fn87 x y r + fn87 y x r))
end RFiltration

end CoreLib
