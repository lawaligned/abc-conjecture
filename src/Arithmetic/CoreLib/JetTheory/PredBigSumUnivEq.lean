module
public import Arithmetic.CoreLib.JetTheory.ActSysActionStruct
public import Arithmetic.CoreLib.ModP.Lemmas11
import Arithmetic.CoreLib.JetTheory.IntegralMulBigSumLawOn

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace CoreLib.JetTheory
open ModP MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense]

private theorem pred20 {L : Type} [ValLattice L] {y : RFiltration L} {c : ℝ≥0} (h : y.lawOn = gaussianReal 0 c) :
    Pred14 y := by
  have var : ∫ a, a ^ 2 ∂gaussianReal 0 c = c := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := c)
  rw [Pred14, RFiltration.nrm_pow_eq_integral, h, var, Real.toNNReal_coe]

theorem pred_bigSum_univ_eq (D : ImpGeZeroImpOmega W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → Omega → ZMod p}
    (hE : IsUniform fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, AdmissibleWt p (γ α)) :
    Pred14 (bigSum Finset.univ fun α => D.field118 (γ α) (E α)) := by
  have zeroLtAnd : IsProbabilityMeasure (D.bigSumUnivEqGtOmit γ E).lawOn :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((RFiltration.real_univ_eq_totalOf _).trans W.mass)⟩
  exact pred20 (y := D.bigSumUnivEqGtOmit γ E) (eq_gaussianReal_zero
    (c := ⟨∑ α, nrm (D.field118 (γ α) (E α)) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩)
    ((RFiltration.memLp_lawOn _).integrable one_le_two) fun _ _ _ h => integral_mul_bigSum_lawOn D hγ hE hp h)

end CoreLib.JetTheory
