module

public import Arithmetic.CoreLib.ModP.NonemptyFinSystem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}

structure FinSystemVecNe.Lift (O : FinSystemVecNe D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (q : OmegaImpZMod W (j + 1)) : Prop where
  field44 : AdmissibleWt p γ
  eqvIsEqvIsEqvIs : EqvIsUniformImp q
  le : Le q fun E => ϱ • ofRV W E
  isUniformImpInner_ : ∀ L, IsUniform L → inner_ (q L) (G.up (j + 1) L) = ϱ * (j * logRatio η)
  eq53 : O.eq53 (q (linFormEvensAbbrev (basisVec 0))) = ϱ • O.G' (basisVec 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  imp2 : ∀ L, IsUniform L → Eq7 (bigSumRangeEq2 W (j + 1) L) (q L) (fn179 D η l j ϱ γ L)

end CoreLib.ModP
