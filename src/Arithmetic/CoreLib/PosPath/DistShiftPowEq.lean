module

public import Arithmetic.CoreLib.PosPath.SqrtMulIntegralIoiZero
import Arithmetic.CoreLib.PosPath.SpreadLeSqrtRank

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace PosPath
variable {L : Type*} [Lattice L] [ShiftLattice L]
theorem sqrtMul_eq_zero (F : PosPath L) : sqrtMulIntegralIoiZero F F = 0 := le_antisymm (by
  simpa using sqrtMul_le_mul_sqrt le_rfl (eq_zero101 F le_rfl) (eq_zero101 F le_rfl))
  (zero_le_sqrtMul2 F F)
theorem sqrtMul_eq_sqrtMul (F G : PosPath L) : sqrtMulIntegralIoiZero F G = sqrtMulIntegralIoiZero G F := by simp only [sqrtMulIntegralIoiZero, add_comm]
private theorem eq439 {F G : PosPath L} (h : sqrtMulIntegralIoiZero F G ≤ 0) : F = G :=
  PosPath.ext (ModularVal.eq345 (le_antisymm
    ((spread_le_sqrt_rank F G).trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)) (ModularVal.zero_le_spread2 _ _)))
theorem sqrtMul_le_sqrtMul_add_sqrtMul (F G H : PosPath L) : sqrtMulIntegralIoiZero F H ≤ sqrtMulIntegralIoiZero F G + sqrtMulIntegralIoiZero G H := by
  rcases le_or_gt (sqrtMulIntegralIoiZero F G) 0 with h₁ | h₁
  · rw [eq439 h₁, sqrtMul_eq_zero, zero_add]
  rcases le_or_gt (sqrtMulIntegralIoiZero G H) 0 with h₂ | h₂
  · rw [eq439 h₂, sqrtMul_eq_zero, add_zero]
  exact sqrtMul_le_sqrtMul_add F G H h₁ h₂
theorem eq399 {F G : PosPath L} (h : sqrtMulIntegralIoiZero F G = 0) : F = G := eq439 h.le
instance : MetricSpace (PosPath L) where
  dist := sqrtMulIntegralIoiZero
  dist_self := sqrtMul_eq_zero
  dist_comm := sqrtMul_eq_sqrtMul
  dist_triangle := sqrtMul_le_sqrtMul_add_sqrtMul
  eq_of_dist_eq_zero := eq399
theorem dist_eq_sqrt_mul_integral_ioi_zero (F G : PosPath L) : dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (fn87 F G r + fn87 G F r)) := rfl
theorem and_eq2 (F G : PosPath L) : ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (ShiftLattice.rank L) ∧
    (∀ r, fn87 F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, fn87 G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ :=
  (massUniv F G).imp fun _ h => ⟨h.mass, h.eq_sub, h.eq_integral_max_sub, h.sqrtMul_pow_eq_integral_pow⟩
theorem integrableOn_ioi_zero3 (F G : PosPath L) : IntegrableOn (fn87 F G) (Set.Ioi 0) := integrableOn_ioi_zero4 F G
theorem spread_le (F G : PosPath L) : ModularVal.spread F.pt G.pt ≤ √(ShiftLattice.rank L) * dist F G := spread_le_sqrt_rank F G
theorem continuous_posPath_imp : Continuous (fn269 : PosPath L → ℝ) :=
  (LipschitzWith.of_dist_le' (K := √(ShiftLattice.rank L)) fun F G =>
    (ModularVal.abs_sub_abs_le3 F.pt G.pt).trans (spread_le F G)).continuous
theorem dist_shift_eq_dist (s : ℝ) (F G : PosPath L) : dist (F.shift s) (G.shift s) = dist F G := by
  simp only [dist_eq_sqrt_mul_integral_ioi_zero, fn87, shift_eq2, ShiftLattice.shift_eq_shift _ s, ShiftLattice.rel_shift_eq_rel]
theorem dist_shift_pow_eq (s : ℝ) (F G : PosPath L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.fn269 - G.fn269) + s ^ 2 * ShiftLattice.rank L :=
  sqrtMul_shift_pow_eq s F G
theorem dist_pow_div_eq (F H : PosPath L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ ShiftLattice.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt)) := by
  have low : ∀ β, val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt) = fn87 F H (-β) := fun β => by
    rw [fn87, ← ShiftLattice.rel_shift_eq_rel β, ← ShiftLattice.shift_add, add_neg_cancel, ShiftLattice.shift_zero_eq, ModularVal.rel, inf_comm]
  simp only [low]
  rw [integral_comp_neg_Iic 0 (fn87 F H), neg_zero, show dist F H ^ 2 = _ from sqrtMul_pow_eq_integral_pow F H,
    integral_add (integrableOn_ioi_zero3 F H) (integrableOn_ioi_zero3 H F), mul_div_cancel_left₀ _ two_ne_zero, add_comm]
  rfl
theorem dist_le_mul_sqrt_rank {F G : PosPath L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ ShiftLattice.shift δ G.pt)
    (h₂ : G.pt ≤ ShiftLattice.shift δ F.pt) : dist F G ≤ δ * √(ShiftLattice.rank L) :=
  sqrtMul_le_mul_sqrt hδ (ModularVal.rel2 h₁) (ModularVal.rel2 h₂)
variable {L' : Type*} [Lattice L'] [ShiftLattice L']
theorem isometry_eqChain (f : L → L') (hi fn94 hs hb) : Isometry (eqChainEq f hi fn94 hs hb) :=
  Isometry.of_dist_eq fun F G => by simp only [dist_eq_sqrt_mul_integral_ioi_zero, fn87, eqChainEq, ← hs, ModularVal.rel, ← hi, fn94]
end PosPath

end CoreLib
