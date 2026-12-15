module

public import Arithmetic.CoreLib.ModP.EqRestrictIco
import Arithmetic.CoreLib.ModP.RepEqGtSum

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense]

theorem ImpGeZeroImpOmega.pred_pred_pred_pred (D : ImpGeZeroImpOmega W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → Omega → ZMod p}
    (hE : IsUniform fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, AdmissibleWt p (γ α)) :
    Pred42 (bigSum Finset.univ fun α => D.field118 (γ α) (E α)) := D.pred_bigSum hγ hE hp

end CoreLib.ModP
