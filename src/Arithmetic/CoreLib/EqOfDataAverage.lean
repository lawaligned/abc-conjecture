module

public import Arithmetic.CoreLib.NSAlongEqGt.ISupEqTopEq
public import Arithmetic.CoreLib.RFiltration.IntegrableEqGtStepSubLtZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone NSAlongEqGt2
universe u

variable {K : Type} [Field K] {M : FinSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem antiAntitone_eq_gt_iSup_eq_gt (fn94 : ExistsEqOne v) (y : κ → M.F) (β : κ → ℝ) :
    AntiAntitoneStep fun b => iSupAlongEq v fun i => (y i).step (b - β i) :=
  RFiltration.antiAntitone_eq_gt_eq (monotone_iSup_eq v) (iSup_eq_top_eq fn94) (iSup_eq_bot_eq v) (dimOf_iSup_sub_dimOf v)
    fun i => (y i).aux30 (β i)

def ofDataEqGtISupEq (fn94 : ExistsEqOne v) (y : κ → M.F) (β : κ → ℝ) : RFiltration (M.Sub ρ) :=
  RFiltration.ofData (fun b => iSupAlongEq v fun i => (y i).step (b - β i)) (antiAntitone_eq_gt_iSup_eq_gt fn94 y β)

theorem ofData_step_eq_iSup (fn94 : ExistsEqOne v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (ofDataEqGtISupEq fn94 y β).step b = iSupAlongEq v fun i => (y i).step (b - β i) := rfl

theorem ofData_step_le_iff (fn94 : ExistsEqOne v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (ofDataEqGtISupEq fn94 y β).step b ≤ S ↔ ∀ i, LatticeSystem.Sub.along (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S :=
  iSup_le_iff

omit [DecidableEq ρ] in
theorem totalOf_sub_eq_card (hm : M.totalOf = 1) : totalOf (M.Sub ρ) = Fintype.card ρ := by
  rw [← mul_one (Fintype.card ρ : ℝ), ← hm]
  exact FinSystem.dimOf_top_sub_eq

theorem dimOf_eq_sub_lt (hm : M.totalOf = 1) (fn94 : ExistsEqOne v) (y : κ → M.F) (β : κ → ℝ) :
    dimOfEqGt v y β = fun b => val ((ofDataEqGtISupEq fn94 y β).step b) - if b < 0 then totalOf (M.Sub ρ) else 0 := by
  rw [totalOf_sub_eq_card hm]
  rfl

theorem eq_ofData_average (hm : M.totalOf = 1) (fn94 : ExistsEqOne v) (y : κ → M.F) (β : κ → ℝ) :
    fn254 v y β = (ofDataEqGtISupEq fn94 y β).average := by
  rw [fn254, dimOf_eq_sub_lt hm fn94, RFiltration.average_eq_integral_step]

theorem ofData_eq_gt_add (fn94 : ExistsEqOne v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    ofDataEqGtISupEq fn94 y (fun i => β i + c) = (ofDataEqGtISupEq fn94 y β).aux30 c := by
  ext1
  funext b
  simp only [ofData_step_eq_iSup, RFiltration.aux_step_eq_step_sub, sub_sub, add_comm c]

theorem ofData_eq_gt_smul (fn94 : ExistsEqOne v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    ofDataEqGtISupEq fn94 (fun i => ξ • y i) (fun i => ξ * β i) = ξ • ofDataEqGtISupEq fn94 y β := by
  ext1
  funext b
  rcases eq_or_ne ξ 0 with rfl | h
  · simp only [ofData_step_eq_iSup, MetricCone.zero_ge_zero_smul, NNReal.coe_zero, zero_mul, sub_zero, RFiltration.zero_rFiltration_step_zero]
    split_ifs
    exacts [iSup_eq_top_eq fn94, iSup_eq_bot_eq v]
  · simp only [ofData_step_eq_iSup, RFiltration.smul_step_step h, sub_div, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h)]

theorem ofData_eq_gt_mul (fn94 : ExistsEqOne v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (ofDataEqGtISupEq fn94 y fun i => s * β i + t * β' i).step c ≤
      (s • ofDataEqGtISupEq fn94 y β ⊞₂ t • ofDataEqGtISupEq fn94 y β').step c := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs.bot_lt
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht.bot_lt
  rw [RFiltration.step_eq_step7]
  refine le_iInf₂ fun c' hc' => (ofData_step_le_iff fn94).2 fun i => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = c - (s * β i + t * β' i) := ⟨_, rfl⟩
  rw [← ha]
  refine le_iSup_of_le (s * (a + β i)) (le_inf ?_ ?_)
  · rw [RFiltration.smul_step_step hs, mul_div_cancel_left₀ _ hs'.ne']
    simpa only [add_sub_cancel_right] using (ofData_step_le_iff fn94 (y := y) (β := β) (b := a + β i)).1 le_rfl i
  · rw [RFiltration.smul_step_step ht]
    refine le_trans (LatticeSystem.Sub.along_along _ ((y i).anti ?_)) ((ofData_step_le_iff fn94).1 le_rfl i)
    have e : c = s * (a + β i) + t * (a + β' i) := by linear_combination -ha - a * hst
    rw [sub_le_iff_le_add, div_le_iff₀ ht']
    linarith [Set.mem_Iio.1 hc']

end CoreLib
