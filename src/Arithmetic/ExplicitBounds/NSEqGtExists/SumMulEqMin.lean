import Arithmetic.ExplicitBounds.FinsetPrimesMem.FinsetPrimesMem

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSEqGtExists

open CoreLib CoreLib.NSAbsFinEq MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def EqGtExists (S : FinsetPrimesMem d n) (Z : σ → omegaImpVariable) (p m : ℝ) : Prop :=
  S.ExistsFinsetPrimesCardLe m fun P => ∃ E, IsUniformEqGt ((P : ℕ) ^ n) Z E p

abbrev primesImpOmegaImpZMod (A : GlobalSystem) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → Omega → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def MemRenamingGroupIsUniform (S : FinsetPrimesMem d n) (w : primesImpOmegaImpZMod A n σ) : Prop :=
  ∀ P ∈ S.fn268, ∀ E (g : RenamingGroup), IsUniform (fun ω α => E α ω) → g • w P E = w P fun α => permute g (E α)

def Pred46 (S : FinsetPrimesMem d n) (Z : σ → omegaImpVariable) (w : primesImpOmegaImpZMod A n σ) (y : A.M.F) (e p m : ℝ) :
    Prop :=
  S.ExistsFinsetPrimesCardLe m fun P => ∀ E, IsUniformEqGt ((P : ℕ) ^ n) Z E p → dist (A.pushforwardEqRes P y) (w P E) ≤ e

def Pred52 (S : FinsetPrimesMem d n) (Z : σ → omegaImpVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  Pred46 S Z (fun P E => S.eq32 P E a) y e p m

def sumMulEqMin (S : FinsetPrimesMem d n) (a b : σ × Fin n → ℝ) : ℝ :=
  ∑ x, ∑ y, a x * eqMin σ n S.κ x y * b y

def sqrtEqGt (S : FinsetPrimesMem d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(sumMulEqMin S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def sumMulOne (S : FinsetPrimesMem d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.field37) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.field36) +
    Fintype.card (σ × Fin n) * (2 * S.field105 * (S.field9 : ℝ) ^ 2)

end ExplicitBounds2.NSEqGtExists
