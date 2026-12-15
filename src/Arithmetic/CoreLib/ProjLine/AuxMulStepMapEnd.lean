module

public import Arithmetic.CoreLib.ProjLine.DimOfEqDimOf
public import Arithmetic.CoreLib.LatticeSystem.BotSubMapEndEq
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone
namespace ProjLine
namespace NSActOnEq
open LatticeSystem LatticeSystem.Sub
variable {K : Type} [Field K] {M : FinSystem.{0} K}

section Cells
variable {c : OppositePair M} {π : ℤ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}

theorem mapEnd_top_le_ge (aux23 : ∀ m, Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.mapEnd (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [RFiltration.zero_rFiltration_step_zero]
  · rw [aux23, RFiltration.smul_step_step (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
    exact inf_le_left

theorem ge_zero_smul_step_mapEnd_eq_bot (neImpImp : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.mapEnd (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).mapEnd (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, MetricCone.zero_smul', RFiltration.zero_eq_zero15, RFiltration.const_rFiltration_step_eq (by simpa using hb), Sub.bot_sub_mapEnd_eq]
  · have lt : m < ⌈b / n⌉ := Int.lt_ceil.2 ((lt_div_iff₀' (Nat.cast_pos.2 hn.bot_lt)).2 hb)
    rw [RFiltration.smul_step_step (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, c.int.1, steps, FinSystem.iSup_sub_mapEnd_eq]
    refine iSup_eq_bot.2 fun i => ?_
    rw [FinSystem.iSup_sub_mapEnd_eq]
    exact iSup_eq_bot.2 fun hi => by rw [← mapEnd_mul_eq_mapEnd, neImpImp m i (lt.trans_le hi).ne, mapEnd_zero_eq_bot]

theorem step_ge_zero_smul (neImpImp : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.mapEnd (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).mapEnd (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  rw [← mapEnd_one_eq (x.step a ⊓ _), ← total]
  refine mapEnd_sum_mem_le fun m _ => ?_
  rcases le_or_gt b (n * m) with hb | hb
  · exact (mapEnd_le_mapEnd _ inf_le_left).trans ((h m a).trans (y.anti (add_le_add_right hb a)))
  · exact (mapEnd_le_mapEnd _ inf_le_right).trans ((ge_zero_smul_step_mapEnd_eq_bot neImpImp steps n hb).trans_le bot_le)

theorem aux_mul_step_mapEnd (aux23 : ∀ m, Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).mapEnd (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.aux30 (n * m : ℤ)).step a).mapEnd (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  have box := RFiltration.step_le_step_add x ((n : ℝ≥0) • c.z) (a - n * m) (n * m)
  rw [sub_add_cancel] at box
  rw [RFiltration.aux_step_eq_step_sub, Int.cast_mul, Int.cast_natCast]
  exact (le_inf (keep _ m) ((mapEnd_le_mapEnd _ le_top).trans (mapEnd_top_le_ge aux23 n m))).trans box
end Cells

end NSActOnEq
end ProjLine
end CoreLib
