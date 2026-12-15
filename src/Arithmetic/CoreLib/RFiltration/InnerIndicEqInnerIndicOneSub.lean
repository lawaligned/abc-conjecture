module

public import Arithmetic.CoreLib.RFiltration.PredIffLeStep
public import Arithmetic.CoreLib.RFiltration.OfDataLeMul

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.RFiltration.NSAbsZeroAbs
open MetricCone
variable {L : Type*} [ValLattice L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem eqLe_eq_one_sub (T : Icc b a) (U : L) : val (T ⊓ eqLe_sup_rightSup_le b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have h₁ : T.1 ⊓ (U ⊓ a ⊔ b) = b ⊔ T.1 ⊓ U := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ T.2.1, inf_assoc, inf_eq_right.2 T.2.2, inf_comm]
  have h₂ := ModularVal.modular b (T.1 ⊓ U)
  rw [← inf_assoc, inf_eq_left.2 T.2.1] at h₂
  change val (T.1 ⊓ (U ⊓ a ⊔ b)) - val b = _
  rw [h₁]
  linarith

theorem inner__indic_eq_inner__indic_one_sub (T : Icc b a) (x : RFiltration L) : inner_ (indic T) (eq52 b a x) = inner_ (indic T.1) x - inner_ (indic b) x := by
  simp only [inner__indic_eq_integral_step_sub_le]
  rw [← integral_sub (integrable_eq_gt_step_sub_le_zero2 _ x) (integrable_eq_gt_step_sub_le_zero2 _ x)]
  refine integral_congr_ae (.of_forall fun c => ?_)
  have h := eqLe_eq_one_sub T (x.step c)
  have h' := ValLattice.eq_one_sub T
  dsimp only
  rw [show (eq52 b a x).step c = eqLe_sup_rightSup_le b a (x.step c) from rfl]
  split_ifs <;> linarith

theorem average_eq_inner__indic_sub_inner__indic (x : RFiltration L) : (eq52 b a x).average = inner_ (indic a) x - inner_ (indic b) x := by
  rw [← inner__indic_top_eq_average, inner__indic_eq_inner__indic_one_sub]
  rfl

variable {x x' : RFiltration L}

end Icc

end CoreLib.RFiltration.NSAbsZeroAbs
