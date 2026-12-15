module

public import Arithmetic.CoreLib.Struct.DistEqDistOnImports
public import Arithmetic.CoreLib.ImpMonotoneLe.Nonempty
public import Arithmetic.CoreLib.Closed.EqCastMatEqGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

variable {N : Type} [Alphabet N] [DecidableEq N]

structure Closed2VarPathImp (Q : VarPath N → Prop) (f : ImpImpImpStructure N) where
  T : Closed2
  U : VarPath N → T.Sub Unit
  U_zero : U VarPath.trivObj = T.o
  mem : ∀ x, Q x → U x ∈ T.C Unit
  gen : T.toSubUnitFintype.GeneralPosition fun p : {x // Q x} × ℝ => T.powerOf p.2 (U p.1.1)
  value : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ), s.AndAnd Q →
    T.toSubUnitFintype.fn269 (LatticeSystem.Sub.fn46 s.v fun i => T.powerOf (-s.β i) (U (s.x i))) = f s

structure FintypeDecidableEqFintype (Q : VarPath N → Prop) (J f : ImpImpImpStructure N) : Prop where
  field133 : Struct52 Q f
  le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ), s.AndAnd Q → f s ≤ J s

variable {Q : VarPath N → Prop} {J f : ImpImpImpStructure N} {Δ : ℕ → ImpImpImpStructure N}
theorem StructUnitFintype.mul_one_mul (h : StructUnitFintype Q J Δ) : FintypeDecidableEqFintype Q J J := ⟨h.field133, fun _ _ => le_rfl⟩
theorem StructUnitFintype.fintypeDecidable47 (h : StructUnitFintype Q J Δ) {ℓ : ℕ} (hℓ : ℓ.Prime) : FintypeDecidableEqFintype Q J (Δ ℓ) :=
  ⟨h.struct4.field133 ℓ hℓ, h.struct4.le ℓ hℓ⟩

def FinsetVarPathImpTameAndImp (Q : VarPath N → Prop) (f : ImpImpImpStructure N) : Prop :=
  ∀ (I : Finset N) (x x' : VarPath N) (ϑ : ℝ), Q x → Q x' → VarPath.TameAndTame I x x' →
    f (ImpImp4.paired x x' ϑ) = ϑ + integralMaxMul (VarPath.distOn I x x') ϑ

namespace Closed2VarPathImp
variable (R : Closed2VarPathImp Q f)
def powerOfExpMul (x : VarPath N) (β t : ℝ) : R.T.Sub Unit :=
  R.T.o ⊓ R.T.powerOf (Real.exp t * β) (R.U (x.rescaleBy (Real.exp t)))
def fn201 (x : VarPath N) (β : ℝ) : R.T.Sub Unit := R.T.existsMemAndBot (Set.range (R.powerOfExpMul x β))
def eqGtSub2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : ImpImp4 N ρ κ) (b : ℝ) : R.T.Sub ρ :=
  LatticeSystem.Sub.fn46 s.v fun i => R.fn201 (s.x i) (b - s.β i)

end Closed2VarPathImp

end CoreLib
