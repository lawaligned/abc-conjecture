import Arithmetic.CoreLib.ModP.AverageEqAverageAnd
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.IsRatAddOneAndOfAbsOmega
import Arithmetic.CoreLib.ModP.BoxAddOne

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
variable [Arithmetic2.NSDef.Def2]
open MetricCone
variable {A : GlobalSystem} (d : DegreeFn A) (n C₀ : ℕ)
def _root_.Arithmetic2.NSDef.OmegaImpPredImpAbs (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s) (V : Omega → ℤ), Pred4 s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.fn65 n C₀ (ex n j)) →
  ∃ y, IsRat d y ((Arithmetic2.NSDef.fn284 s) + 1) (s.lam ^ c) ∧ Arithmetic2.NSDef.Eq20 𝒮 ((Arithmetic2.NSDef.invPowDefDef s) a) ((Arithmetic2.NSDef.invPowDefDef s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
variable {n C₀}
def _root_.Arithmetic2.NSDef.PredImpExistsIsRatAdd {s : Sc} (𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s) (x : ∀ p : PrimeWindow C₀ s.J, (Omega → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, Pred45 s.J z L → ∃ y, IsRat d y ((Arithmetic2.NSDef.fn284 s) + 1) D ∧ Arithmetic2.NSDef.Eq20 𝒮 ε ε y x L
def _root_.Arithmetic2.NSDef.fn75 (s : Sc) : ℝ := (1 + 3 / √(Arithmetic2.NSDef.fn284 s)) * lo (Arithmetic2.NSDef.invPow s) s.lam * logRatio (Arithmetic2.NSDef.invPow s)
variable (n C₀)
def _root_.Arithmetic2.NSDef.MulLogDefLeImpLe (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s) (z : ℝ), 10 * s.logDefFilter n C₀ ≤ z →
  z ≤ C₁ * s.J → Arithmetic2.NSDef.PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G j) z ((Arithmetic2.NSDef.invPowDefDef s) a) ((Arithmetic2.NSDef.fn75 s) * j * z + s.lam ^ c)
end CoreLib.ModP
