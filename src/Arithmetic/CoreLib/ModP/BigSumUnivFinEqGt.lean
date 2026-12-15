module

public import Arithmetic.CoreLib.ModP.LiftOneSmulWindowIndAndEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def bigSumUnivFinEqGt (T : ∀ l : Λ, Zero3 D n η l) (a : Λ × Fin n → ℝ≥0) : OmegaImpZMod W n := fun E =>
  bigSum Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E
def eqGtOneSubSum (D : ImpGeZeroImpOmega W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : OmegaImpZMod W n := fn244 D n fun _ => 1 - ∑ l ∈ Λ, windowInd η l

end CoreLib.ModP
