import Arithmetic.CoreLib.ModP.AlmostAllMulLamInvOne
import Arithmetic.CoreLib.ModP.BoxAddOne
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.PredImpExistsIsRatAdd
import Arithmetic.CoreLib.ModP.Lemmas15
import Arithmetic.CoreLib.ModP.DistPushforwardEqAverageLe
import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpImp2
variable [Arithmetic2.NSDef.Def2]
open MetricCone
variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}
structure _root_.Arithmetic2.NSDef.ImpImp5 (d : DegreeFn A) {s : Sc} (𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : Omega → ℤ
  Y : Omega → ℤ
  loc3 : Loc X
  loc4 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  isRatAddOne : IsRat d y₁ ((Arithmetic2.NSDef.fn284 s) + 1) D₁
  isRatAddOne2 : IsRat d y₂ ((Arithmetic2.NSDef.fn284 s) + 1) D₂
  eqGtAddOne2 : Arithmetic2.NSDef.Eq20 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.addOne2 j α) X
  lift₂ : Arithmetic2.NSDef.Eq20 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → Ren
  E₁ : ∀ p : PrimeWindow C₀ s.J, Omega → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PrimeWindow C₀ s.J, Omega → ZMod ((p.1 : ℕ) ^ n)
  isUniform : ∀ p, IsUniform (paired (E₁ p) (E₂ p))
  hat : ∀ p v, IsUniformEqGtAnd s (addMul (E₁ p) (E₂ p) (fn144 k v)) (permute (g v) X) ∧ IsUniformEqGtAnd s (E₂ p) (permute (g v) Y)
abbrev _root_.Arithmetic2.NSDef.ImpImp5.x {s : Sc} {𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : Arithmetic2.NSDef.ImpImp5 d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : PrimeWindow C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := fn225 (𝒮 p).T j α (addMul (U.E₁ p) (U.E₂ p) (fn144 k v)) (U.E₂ p)
variable (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include hA h₀
end CoreLib.ModP.NSImpImp2
