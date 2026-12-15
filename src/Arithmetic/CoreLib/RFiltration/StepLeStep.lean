module

public import Arithmetic.CoreLib.RFiltration.InnerConstEqMul
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
open MetricCone
variable {L : Type*} [ValLattice L]

theorem one_le7 {x y : RFiltration L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂joint x y, p.1 ≤ p.2 := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂joint x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a : ℝ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      joint_real_ici_univ, joint_real_ici_eq_step, inf_eq_left.2 (h _), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge hmem.2⟩

theorem lawOn_eq_lawOn {x y : RFiltration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.average ≤ x.average) : x.lawOn = y.lawOn := by
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[joint x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_eq_gt_one_joint x y) (integrable_eq_gt_joint x y) (one_le7 h)]
    refine le_antisymm (integral_mono_ae (integrable_eq_gt_one_joint x y) (integrable_eq_gt_joint x y) (one_le7 h)) ?_
    rwa [← average_eq_integral_one_joint, ← average_eq_integral_joint]
  rw [← joint_map_eq_lawOn2 x y, ← joint_map_eq_lawOn x y]
  exact Measure.map_congr eq

theorem step_le_step3 {x y z : RFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [step_eq_step7, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem lawOn_eq_joint_map_eq_gt_one {x y z : RFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.average ≤ x.average + y.average) : z.lawOn = (joint x y).map fun p => p.1 + p.2 := by
  rw [← lawOn_eq_joint_map, lawOn_eq_lawOn (step_le_step3 h) (by rwa [average_eq_average_add_average])]

end RFiltration
end CoreLib
