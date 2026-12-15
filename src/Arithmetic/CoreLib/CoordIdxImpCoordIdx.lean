module

public import Arithmetic.CoreLib.Closed2VarPathImp.IntegrableEqGtEqGtOfIntegrableEqImports

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

structure CoordIdxImpCoordIdx where
  J : ImpImpImpStructure CoordIdx
  Δ : ℕ → ImpImpImpStructure CoordIdx
  M : FinSystem.{0} ℚ
  F : VarPath CoordIdx → M.F
  model : StructUnitFintype VarPath.IsTame J Δ
  rep : Struct41 VarPath.IsTame J M F
  gen : ∀ (ι : Type) [Fintype ι], M.exists2 (fn92 VarPath.IsTame F) ι = Set.univ
  prod : FinsetDisjointImp VarPath.IsTame F
  add : ∀ I I' (x x' : VarPath CoordIdx), x.Tame I → x'.Tame I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : VarPath CoordIdx), x.Tame I → F (x.lift ϱ I) = (ϱ • F (VarPath.F (ofCoords I))) ⊞₂ F x
  aux67 : ∀ (ϱ : ℝ≥0) I (x x' : VarPath CoordIdx), x.Tame I → x'.Tame I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')

def FinSystemZeroMass.FintypeDecidableEqFintype20 (m : FinSystemZeroMass CoordIdx) (J : ImpImpImpStructure CoordIdx) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 CoordIdx ρ κ) (I : Finset CoordIdx),
    s.AndAnd VarPath.IsTame → s.Supported I →
      Tendsto (fun ϱ : ℝ => finiteEqOfFinite m.F (s.eqGtDefDefRescaleImpImp (VarPath.lift ϱ I))) atTop (𝓝 (J s))

end CoreLib
