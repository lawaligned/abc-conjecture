module

public import Arithmetic.CoreLib.ConvexityImports
public import Arithmetic.CoreLib.Sample

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

open Classical in
def LatticeSystem.Sub.fn169 {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (LatticeSystem.Sub.piProd fun _ : κ => S) ⊓
    (LatticeSystem.Sub.piProd fun _ : ι => T).pullback fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0

variable {N : Type} [Alphabet N] [DecidableEq N] {K : Type} [Field K]

def iSupAlongEq {M : FinSystem.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, LatticeSystem.Sub.along (fun j => (v j i : K)) (U i)

open Classical in
def finiteEqOfFinite {M : FinSystem.{u} K} (F : VarPath N → M.F) : ImpImpImpStructure N := fun {ρ _} s =>
  if h : Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (FinSystem.dimOf (iSupAlongEq s.v fun i => (F (s.x i)).step (b - s.β i)) -
      if b < 0 then (Fintype.card ρ : ℝ) else 0)
  else 0

def absExistsAnd {M : FinSystem.{u} K} (Q : VarPath N → Prop) (F : VarPath N → M.F) (I : Finset N) :
    Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.Tame I ∧ U = (F x).step a}

def FinsetDisjointImp {M : FinSystem.{u} K} (Q : VarPath N → Prop) (F : VarPath N → M.F) : Prop :=
  ∀ (I I' : Finset N), Disjoint I I' → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ), LatticeSystem.Struct70 (absExistsAnd Q F I) ι S → LatticeSystem.Struct70 (absExistsAnd Q F I') κ T →
    FinSystem.dimOf (M := M) (S.fn169 T) = FinSystem.dimOf S * FinSystem.dimOf T

def FinsetVarPathImp {M : FinSystem.{u} K} (Q : VarPath N → Prop) (F : VarPath N → M.F) : Prop :=
  ∀ (I : Finset N) (x x' : VarPath N), Q x → Q x' → VarPath.TameAndTame I x x' → ∀ p q r : ℝ,
    p ^ 2 = VarPath.innerOn I x x → p * q = VarPath.innerOn I x x' →
    q ^ 2 + r ^ 2 = VarPath.innerOn I x' x' →
    ∀ a b, FinSystem.dimOf (M := M) ((F x).step a ⊓ (F x').step b) = gaussianRealZeroOne p q r a b

open MetricCone in
structure Struct30 where
  M : FinSystem.{0} ℚ
  mass : M.totalOf = 1
  F : VarPath BitIdx → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → VarPath BitIdx) (a : κ → ℝ)
    (g : Equiv.Perm (Sample BitIdx)), (∀ i, (x i).PosPath) → IsRenaming g →
    FinSystem.dimOf (iSupAlongEq v fun i => (F ((x i).move g)).step (a i)) =
      FinSystem.dimOf (iSupAlongEq v fun i => (F (x i)).step (a i))
  normal : FinsetVarPathImp VarPath.PosPath F
  add : ∀ (I I' : Finset BitIdx) (x x' : VarPath BitIdx), x.PosPath → x'.PosPath → x.Tame I → x'.Tame I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : FinsetDisjointImp VarPath.PosPath F
  Δ : ℕ → ImpImpImpStructure BitIdx
  struct4 : Struct16 VarPath.PosPath (finiteEqOfFinite F) Δ

def Pred17 : Prop := Nonempty Struct30

end CoreLib
