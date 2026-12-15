import Arithmetic.CoreLib.ModP.AverageEqAverageAnd
import Arithmetic.CoreLib.ModP.WindowInd
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.IsRatAddOneAndOfAbsOmega
import Arithmetic.CoreLib.ModP.EqvIsAddOne2

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpImp2
variable [Arithmetic2.NSDef.Def2]
open MetricCone
theorem _root_.Arithmetic2.NSDef.zero_invPow_lam : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, zero2 (Arithmetic2.NSDef.invPow s) s.lam := by
  filter_upwards [Arithmetic2.NSDef.le254 3 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le_lam 0 (Arithmetic2.NSDef.le204 (by norm_num))] with s ht hl
  have h : (Arithmetic2.NSDef.fn284 s)⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < (Arithmetic2.NSDef.fn284 s)⁻¹ := by positivity
  refine window (by change 0 < (Arithmetic2.NSDef.fn284 s)⁻¹ ^ 2; positivity) ?_ hl
  change (Arithmetic2.NSDef.fn284 s)⁻¹ ^ 2 < _
  nlinarith
theorem _root_.Arithmetic2.NSDef.zero_le_one_add_div_sqrt_mul : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, 0 ≤ (1 + 3 / √(Arithmetic2.NSDef.fn284 s)) * lo (Arithmetic2.NSDef.invPow s) s.lam * logRatio (Arithmetic2.NSDef.invPow s) ∧
    (1 + 3 / √(Arithmetic2.NSDef.fn284 s)) * lo (Arithmetic2.NSDef.invPow s) s.lam * logRatio (Arithmetic2.NSDef.invPow s) ≤ s.lam := by
  filter_upwards [Arithmetic2.NSDef.zero_invPow_lam,
    Arithmetic2.NSDef.le254 1 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le_lam 0 (Arithmetic2.NSDef.le204 (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √(Arithmetic2.NSDef.fn284 s) := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √(Arithmetic2.NSDef.fn284 s) ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo (Arithmetic2.NSDef.invPow s) s.lam := by linarith [h.divLe]
  have h₄ : 0 ≤ logRatio (Arithmetic2.NSDef.invPow s) := by linarith [h.divLeLogRatio, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √(Arithmetic2.NSDef.fn284 s)) * lo (Arithmetic2.NSDef.invPow s) s.lam * logRatio (Arithmetic2.NSDef.invPow s) ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.logRatio_le, h.small]
    _ = s.lam := by ring
end CoreLib.ModP.NSImpImp2
