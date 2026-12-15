module

public import Arithmetic.CoreLib.RFiltration.PushforwardSmulEqSmul
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage
import Arithmetic.CoreLib.NSAverage.TendstoEqGtMulIntegralMaxSub

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace CoreLib.ModP.NSFintypeImpZero
open MetricCone RFiltration
variable {L : Type*} [ValLattice L] {n n' x y : RFiltration L}

theorem lawOn_eq_joint_map_eq_gt_min (x y : RFiltration L) : (x ⊓ y).lawOn = (joint x y).map fun p => min p.1 p.2 :=
  lawOn_eq _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, step_eq2, ← joint_real_ici_eq_step]
    congr 1
    ext p
    simp [Prod.le_def]

theorem integral_max_sub_one (x y : RFiltration L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂joint x y = y.average - (x.aux30 r ⊓ y).average := by
  have int : Integrable (fun p : ℝ × ℝ => min (p.1 + r) p.2) (joint x y) :=
    ((integrable_eq_gt_one_joint x y).add (integrable_const r)).inf (integrable_eq_gt_joint x y)
  rw [average_eq_integral_joint x y, RFiltration.average, lawOn_eq_joint_map_eq_gt_min, integral_map (by fun_prop) (by fun_prop), joint_aux_eq_joint,
    integral_map (by fun_prop) (by fun_prop), ← integral_sub (integrable_eq_gt_joint x y) int]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem average_eq_average_add (h : Opposite n n') (hx : Pred64 n n' x) (hy : Pred64 n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).average = (x ⊓ y).average + n.average := by
  refine le_antisymm ?_ ?_
  · have le : (x ⊞₂ n) ⊓ (y ⊞₂ n) ⊞₂ n' ≤ x ⊓ y :=
      le_inf ((le250 inf_le_left le_rfl).trans_eq (h.eq528 hx))
        ((le250 inf_le_right le_rfl).trans_eq (h.eq528 hy))
    have := le263 le
    rw [average_eq_average_add_average, h.average] at this
    linarith
  · rw [← average_eq_average_add_average]
    exact le263 (le_inf (le250 inf_le_left le_rfl) (le250 inf_le_right le_rfl))

theorem pred_aux (hx : Pred64 n n' x) (r : ℝ) : Pred64 n n' (x.aux30 r) := fun a => hx (a - r)

theorem joint_map_eq_gt (h : Opposite n n') (hx : Pred64 n n' x) (hy : Pred64 n n' y) :
    ((joint (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (joint x y).map fun q => q.1 - q.2 := by
  have int : ∀ u v : RFiltration L, Integrable (fun t => t) ((joint u v).map fun q => q.1 - q.2) := fun u v =>
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((integrable_eq_gt_one_joint u v).sub (integrable_eq_gt_joint u v))
  have cut : ∀ (u v : RFiltration L) (r : ℝ), ∫ t, max (t - r) 0 ∂((joint u v).map fun q => q.1 - q.2) =
      u.average - (v.aux30 r ⊓ u).average := fun u v r => by
    rw [← integral_max_sub_one, joint_eq_joint_map v u, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    rfl
  refine NSAverage.eq247 (int _ _) (int _ _) fun r => ?_
  rw [cut, cut, ← aux_eq_aux6, average_eq_average_add h (pred_aux hy r) hx, average_eq_average_add_average]
  ring

end CoreLib.ModP.NSFintypeImpZero
