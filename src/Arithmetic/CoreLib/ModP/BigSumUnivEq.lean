module

public import Arithmetic.CoreLib.ModP.OmegaImpZMod
public import Arithmetic.CoreLib.ModP.UnitEqGtEqEqGtOfExistsFinSystem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p}

def bigSumUnivEq (W : ModPSystem p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → Omega → ZMod (p ^ n)) : W.M.F :=
  bigSum Finset.univ fun α => bigSumRangeEq2 W n (E α)
def mulSum {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → Omega → R) : Omega → R := fun ω => ∑ α, a α * E α ω
def eqGtPDigit {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n)) (E : σ → Omega → ZMod (p ^ n)) : Omega → ZMod p :=
  mulSum (fun α => pDigit p 0 (a α)) fun α => pDigit p i ∘ E α
def fn225 {n : ℕ} (q y : OmegaImpZMod W n) (E₁ E₂ : Omega → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (absInftyEq E₁ E₂ s) ⊞₂ y (absInftyEqGtAbs E₁ E₂ s)
def addOneAdd (D : ImpGeZeroImpOmega W) (η l : ℝ) (j : ℕ) (E₁ E₂ : Omega → ZMod (p ^ (j + 1))) : W.M.F :=
  (eqGtWindowInd D η l j).up (j + 1) E₁ ⊞₂ (eqGtWindowInd D η l j).up (j + 1) E₂
def eqGtEqGtMulOne (D : ImpGeZeroImpOmega W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : Omega → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  eqGtEq5 p C (fun v => D.field118 (γ * (1 - windowInd η l)) (absInftyEq (pDigit p 0 ∘ E₁) (pDigit p 0 ∘ E₂) v)) s ⊞₂
    eqGtEq5 p C (fun v => D.field118 (γ * windowInd η l) (absInftyEq (pDigit p j ∘ E₁) (pDigit p j ∘ E₂) v)) s

end CoreLib.ModP
