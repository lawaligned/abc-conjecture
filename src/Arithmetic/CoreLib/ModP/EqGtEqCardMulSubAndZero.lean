module

public import Arithmetic.CoreLib.ModP.EqGtAbbrev
public import Arithmetic.CoreLib.ModP.SumMemRangeAddOne
import Arithmetic.CoreLib.ModP.EqGtEqCardMulMinSubAnd

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP

section R
variable {p : ℕ} [Fact p.Prime]
theorem elimDiv_zMod_onePoint_eq (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < defOnePointEq (fun _ => a) (zeroFinsetZMod p) f g) :
    elimDivCoeff f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨ elimDivCoeff f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) :=
  NSContinuousGeZero.elimDiv_zMod_onePoint_eq_zMod_or_elimDiv hp ha h hpos
variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
theorem eqGt_eq_card_mul_sub_and_zero (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (eqGtAbbrev N ω : ℝ) = N.card * ω - 2 ∧ (0 < eqGtAbbrev N ω → eq12 N ω = id) := by
  have hd := NSContinuousGeZero.eqGt_eq_card_mul N ω h₁ h₂
  refine ⟨hd, fun h => (NSContinuousGeZero.eqGt_eq_card_mul_min_sub_and N ω ?_).2⟩
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith), ← hd]
  exact h
theorem eqGt_eq_sub_mul_and_zero_lt (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) :
    (eqGtAbbrev N ω : ℝ) = 4 - 3 * ω ∧ (0 < eqGtAbbrev N ω → eq12 N ω = id) := by
  have hd := NSContinuousGeZero.eqGt_eq_sub_mul N ω h3 h₁ h₂
  refine ⟨hd, fun h => (NSContinuousGeZero.eqGt_eq_card_mul_min_sub_and N ω ?_).2⟩
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h' : (0 : ℝ) < eqGtAbbrev N ω := h
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith
theorem mul_eqGt_le_mul (h3 : N.card = 3) (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * eqGtAbbrev N ω ≤ 3 * ω := by
  have := NSContinuousGeZero.eqGt_le_mul_div N ω h3 h
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith
theorem zeroFinset_zMod_onePoint_eq (hp : 7 ≤ p) (h : 0 < eqGtAbbrev (zeroFinsetZMod p) ω) :
    eq12 (zeroFinsetZMod p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      eq12 (zeroFinsetZMod p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨a, f, g, ha, hfg, hpos, h6⟩ := NSContinuousGeZero.even_and_isCoprime_and (zeroFinsetZMod p) ω h
  exact h6 ▸ elimDiv_zMod_onePoint_eq hp ha hfg hpos
end R

end CoreLib.ModP
