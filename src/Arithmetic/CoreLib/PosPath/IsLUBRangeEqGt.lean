module

public import Arithmetic.CoreLib.PosPath.DistShiftPowEq
import Arithmetic.CoreLib.NSAbsSubAdd.IsLUBRangeEqGtShiftMulShift
import Arithmetic.CoreLib.NSAbsSubAdd.DistPowLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace PosPath
variable {L : Type*} [Lattice L] [ShiftLattice L]
theorem convexity2 : Convexity (PosPath L) where
  toCompleteSpace := NSAbsSubAdd.completeSpace
  exists3 F G := by
    obtain ⟨M, -, cn⟩ := NSAbsSubAdd.isLUB_range_eq_gt_shift_mul_shift F G (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
    exact ⟨M, fun H => by linarith [cn H]⟩
instance : Convexity (PosPath L) := convexity2
theorem isLUB_range_eq_gt2 (F G : PosPath L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => ShiftLattice.shift (τ * s) F.pt ⊓ ShiftLattice.shift (-(1 - τ) * s) G.pt)
    (Convexity.geodPt F G τ).pt := by
  obtain ⟨M, lub, cn⟩ := NSAbsSubAdd.isLUB_range_eq_gt_shift_mul_shift F G h
  have h₁ := cn F
  have h₂ := cn G
  rw [dist_self] at h₁ h₂
  rw [dist_comm G M, dist_comm G F] at h₂
  rwa [← Convexity.eq_geodPt2 h (p := M) (le_of_sq_le_sq (by linarith) (mul_nonneg h.1 dist_nonneg))
    (le_of_sq_le_sq (by linarith) (mul_nonneg (sub_nonneg.2 h.2) dist_nonneg))]
theorem geodPt_eq_one_sub_mul_add_mul (F G : PosPath L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (Convexity.geodPt F G τ).fn269 = (1 - τ) * F.fn269 + τ * G.fn269 := by
  by_contra ne
  set M := Convexity.geodPt F G τ
  set e := (1 - τ) * F.fn269 + τ * G.fn269 - M.fn269 with he
  have e₀ : e ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
  have bound : ∀ s, 2 * (s * e) ≤ τ ^ 2 * dist F G ^ 2 := fun s => by
    have cn := Convexity.dist_geodPt_pow_le_one_sub_mul F G (F.shift s) h
    rw [dist_shift_pow_eq, dist_shift_pow_eq, dist_shift_pow_eq, dist_self] at cn
    rw [he]
    linarith [sq_nonneg (dist F M)]
  have := bound ((τ ^ 2 * dist F G ^ 2 + 1) / e)
  rw [div_mul_cancel₀ _ e₀] at this
  linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg (dist F G))]
theorem isClosedConvex_abs_eq {c : ℝ} (ne : ∃ F : PosPath L, F.fn269 = c) : Convexity.IsClosedConvex {F : PosPath L | F.fn269 = c} where
  closed := isClosed_eq continuous_posPath_imp continuous_const
  convex F hF G hG τ h := by
    rw [Set.mem_ofPred_eq] at hF hG ⊢
    rw [geodPt_eq_one_sub_mul_add_mul F G h, hF, hG]; ring
  ne := ne
end PosPath

end CoreLib
