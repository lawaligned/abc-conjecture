module

public import Arithmetic.CoreLib.FinSystem.Closed2EqGtAbs
public import Arithmetic.CoreLib.EqGtLeAddCardMulAverageImports
import Arithmetic.CoreLib.NSAlongLePow.AverageEqCardMul
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open scoped NNReal
noncomputable section
namespace CoreLib.NSAddSumMul
open MetricCone NSAlongEqGt2
universe u

variable {K : Type} [Field K] {M : FinSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 h6 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem eq_gt_eq_add_card_mul_average (hm : M.totalOf = 1) (fn94 : ExistsEqOne v) (h : M.Indep 𝒲 h6) (c : LatticeSystem.Closed2 𝒲)
    (c' : LatticeSystem.Closed2 h6) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ h6 Unit)
    (β : κ → ℝ) : fn254 v (fun i => y i ⊞₂ z) β = fn254 v y β + Fintype.card ρ * z.average := by
  refine le_antisymm (by simpa only [eq70 z] using eq_gt_le_add_card_mul_average hm fn94 z y β) ?_
  rw [eq_ofData_average hm fn94, eq_ofData_average hm fn94, ← NSAlongLePow.average_eq_card_mul, ← RFiltration.average_eq_average_add_average]
  refine RFiltration.average_le_average (RFiltration.step_le_step3 fun a b => ?_)
  rw [ofData_step_eq_iSup, ofData_step_eq_iSup, FinSystem.step_eq_step_pow, iSup_eq_castMat, ← h.eq_gt_eq_pow2 c c' _ (fun i => hy i _) (hz b),
    ← iSup_eq_castMat]
  refine monotone_iSup_eq v fun i => ?_
  rw [add_sub_right_comm]
  exact RFiltration.step_le_step_add _ _ _ _

end CoreLib.NSAddSumMul
