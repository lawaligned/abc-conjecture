module

public import Arithmetic.CoreLib.ModP.TendstoEqGtFrobLimitEqGtAtTop

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSStruct4
open MetricCone ProjLine

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] {α : Type*} {l : Filter α}

theorem eq131 {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  rw [← inv_smul_smul₀ hc x, h, inv_smul_smul₀ hc]

theorem tendsto_eq_gt_smul {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) :=
  (MetricCone.continuous_ge_zero_eq_gt_one_smul.tendsto (c', x')).comp (hc.prodMk_nhds hx)

theorem tendsto_eq_gt_atTop6 [Convexity X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) :=
  (continuous_eq_gt_one.tendsto (x', y')).comp (f := fun i => (x i, y i)) (hx.prodMk_nhds hy)
end Cone

theorem tendsto_eq_gt_mul_pow_div_pow (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.coe_nonneg).comp (tendsto_eq_gt_pow p)

variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem integralIn_unit2 {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') {z : M.F} {R : ℕ} (h : IntegralIn z R) :
    IntegralIn (d.unit2 z) R :=
  ⟨fun a => congrArg (d.eq53 Unit) (h.1 a), (congrArg (d.eq53 Unit) h.2.1).trans (d.top_eq Unit),
    (congrArg (d.eq53 Unit) h.2.2).trans (RFiltration.bot_eq_bot4 _ (d.dimOfEqDimOf Unit))⟩

end CoreLib.ModP.NSStruct4
