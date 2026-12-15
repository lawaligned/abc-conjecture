import Arithmetic.CoreLib.ModP.BoxAddOne
import Arithmetic.CoreLib.ModP.DistCondProjSmulOfRVOfExistsAbs
import Arithmetic.CoreLib.ModP.AddOneMulLam
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.PredImpOfAbsOmega
import Arithmetic.CoreLib.ModP.MulLogAddOne

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
variable [Arithmetic2.NSDef.Def2]
open MetricCone
variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ} (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include hA h₀
set_option linter.unusedSectionVars false in
theorem _root_.Arithmetic2.NSDef.mulLog_zero (C₁ : ℝ) (a : ℕ) : Arithmetic2.NSDef.MulLogDefLeImpLe d n C₀ C₁ 0 a 0 := by
  filter_upwards [Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and,
    Arithmetic2.NSDef.le254 0 (Arithmetic2.NSDef.le204 (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.trivObj hA).mono (by linarith) (by simp), AlmostAll.aux255 (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.zeroEqZero E hE.1, Struct63.zero_eq_zero30]
  exact ((pushforwardEq_average_eq_average p.1 0).2.trans nrm_zero_eq_zero).trans_le (pos a).le
end CoreLib.ModP
