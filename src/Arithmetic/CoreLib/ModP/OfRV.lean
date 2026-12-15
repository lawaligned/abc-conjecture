module

public import Arithmetic.CoreLib.ModP.DependsOnRV

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

class FieldSystem.IsDense {K : Type} [Field K] (W : FieldSystem K) : Prop where
  dense : ∀ (ι : Type) [Fintype ι], W.M.exists2 W.fn143 ι = Set.univ
  le24 : ∃ α : K, α ≠ 0 ∧ α ≠ 1

namespace ModP
variable {K : Type} [Field K] (W : FieldSystem K) {Γ Δ : Type}

theorem smul_eq_smul22 : ∀ (g : Ren) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y := W.eqEq_smul_eq_smul
instance : SMulCommClass Ren ℝ≥0 W.M.F := ⟨smul_eq_smul22 W⟩

def ofRV (Z : Omega → Γ) : W.M.F := W.F (VarPath.F (Setoid.ker Z))
def leSubTopDef (I : Finset CoordIdx) : W.M.F := W.F (VarPath.leSubOne ⊤ I)
def Struct4.top (B : Struct4) : W.M.F := W.F (VarPath.F B.aux45)
def Struct4.sub6 (B : Struct4) : W.M.F := B.g • leSubTopDef W B.I
def StepMemExists (y : W.M.F) : Prop := ∀ t, y.step t ∈ W.M.exists2 W.fn143 Unit
def absExistsDisjoint (I : Finset CoordIdx) : Set (W.M.Sub Unit) := {U | ∃ I', Disjoint I I' ∧ U ∈ absExistsAnd VarPath.IsTame W.F I'}
def MemExistsAbsExists (I : Finset CoordIdx) {ι : Type} [Fintype ι] (S : W.M.Sub ι) : Prop := S ∈ W.M.exists2 (absExistsDisjoint W I) ι
def StepDefPred (I : Finset CoordIdx) (y : W.M.F) : Prop := ∀ t, MemExistsAbsExists W I (y.step t)
def Struct4.Pred49 (B : Struct4) (y : W.M.F) : Prop := StepDefPred W B.I (B.g⁻¹ • y)
def Pred42 {L : Type} [ValLattice L] (x : RFiltration L) : Prop := ∀ k : ℕ, Integrable (fun t : ℝ => t ^ (2 * k)) x.lawOn ∧
  ∫ t, t ^ (2 * k) ∂x.lawOn ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * nrm x ^ (2 * k)

end ModP
end CoreLib
