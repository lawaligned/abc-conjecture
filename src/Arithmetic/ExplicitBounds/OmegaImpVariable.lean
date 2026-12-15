import Arithmetic.CoreLib.NSAbsFinEq.EqGtIffPrimesEq
import Arithmetic.CoreLib.NSAbsFinEq.EqFilterEqGtMul
import Arithmetic.CoreLib.NSAbsFinEq.TendstoFilterAtTop
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq

abbrev omegaImpVariable := Omega → ℤ

variable {σ τ : Type} [Fintype σ] [Fintype τ]

def mapEqGtDefImp (Z : σ → omegaImpVariable) : Measure (σ → ℤ) := eqGt12.map fun ω α => Z α ω

def LocAndISupMapEqEq (Z : σ → omegaImpVariable) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ iSupSetAbs (mapEqGtDefImp Z) (Measure.pi fun α => fn34 (z α)) ≤ π

def LocAndISup (X : omegaImpVariable) (x π : ℝ) : Prop := Loc X ∧ iSupSetAbs (eqGt12.map X) (fn34 x) ≤ π

def Pred48 (Z Z' : σ → omegaImpVariable) (π : ℝ) : Prop :=
  prOf (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π

def ISupMapEq (Z : σ → omegaImpVariable) (Q : σ → ℕ) (π : ℝ) : Prop :=
  iSupSetAbs (eqGt12.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => uniformOnIcoZero (Q α : ℤ)) ≤ π

def permuteDefUpdateEq (g : RenamingGroup) (Z : σ → omegaImpVariable) : σ → omegaImpVariable := fun α => permute g (Z α)

def updateEqGt [DecidableEq σ] (Z : σ → omegaImpVariable) (α γ : σ) (β χ : ℤ) : σ → omegaImpVariable :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω

def DependsOnSetCoordIdx (V : τ → omegaImpVariable) (w : τ → ℝ) (I' : Finset CoordIdx) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set CoordIdx)) ∧ mapEqGtDefImp V = Measure.pi fun β => fn34 (w β)

def IsUniformEqGt [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → omegaImpVariable) (E : σ → Omega → ZMod q) (p : ℝ) :
    Prop :=
  IsUniform (fun ω α => E α ω) ∧ prOf (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end ExplicitBounds2
