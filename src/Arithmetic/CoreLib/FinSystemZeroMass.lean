module

public import Arithmetic.CoreLib.VarPath.NormPowEqInnerOnImports
public import Arithmetic.CoreLib.FinSystem.Closed2EqGtAbs
public import Arithmetic.CoreLib.EqGtLeAddCardMulAverageImports

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

variable {N : Type} [Alphabet N] [DecidableEq N]

structure FinSystemZeroMass (N : Type) [Alphabet N] [DecidableEq N] where
  M : FinSystem.{0} ℚ
  mass : M.totalOf = 1
  F : VarPath N → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → VarPath N) (a : κ → ℝ)
    (g : Equiv.Perm (Sample N)), (∀ i, (x i).PosPath) → IsRenaming g →
    FinSystem.dimOf (iSupAlongEq v fun i => (F ((x i).move g)).step (a i)) =
      FinSystem.dimOf (iSupAlongEq v fun i => (F (x i)).step (a i))
  normal : FinsetVarPathImp VarPath.PosPath F
  add : ∀ (I I' : Finset N) (x x' : VarPath N), x.PosPath → x'.PosPath → x.Tame I → x'.Tame I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : FinsetDisjointImp VarPath.PosPath F
  Δ : ℕ → ImpImpImpStructure N
  struct4 : Struct16 VarPath.PosPath (finiteEqOfFinite F) Δ

def Struct30.massMoveNormal (m : Struct30) : FinSystemZeroMass BitIdx :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.struct4⟩

structure Struct41 (Q : VarPath N → Prop) (J : ImpImpImpStructure N) (M : FinSystem.{0} ℚ) (F : VarPath N → M.F) : Prop where
  mass : M.totalOf = 1
  zero : F VarPath.trivObj = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ), s.AndAnd Q → finiteEqOfFinite F s = J s

def fn92 {K : Type} [Field K] {M : FinSystem.{u} K} (Q : VarPath N → Prop) (F : VarPath N → M.F) : Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
def oneStepCoreLib2 {K : Type} [Field K] {M : FinSystem.{u} K} (Q : VarPath N → Prop) (F : VarPath N → M.F)
    (p : {x // Q x} × ℝ) : M.Sub Unit := (F p.1.1).step p.2

end CoreLib
