module

public import Arithmetic.CoreLib.Networks.EqGtSSupPushEq
public import Arithmetic.CoreLib.Networks.CMFieldProperties
public import Arithmetic.CoreLib.ISupAlongEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
open MetricCone

abbrev BoolAbbrevFinset (E : Finset ℝ) : Type := Bool ⊕ E

abbrev StructVariableDef (ρ κ : Type) (I : Finset BitIdx) (j : ℕ) : Type := (κ ⊕ ρ) × Struct36 I j

variable {ρ κ : Type}

def absInlFalse4 (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (E : Finset ℝ) (j : ℕ) (r : ρ) (i : κ) (ω : CMFieldProperties I j) :
    BoolAbbrevFinset E → StructVariableDef ρ κ I j
  | .inl false => (.inl i, ω.fn225 ⊥)
  | .inl true => (.inr r, ω.fn225 ⊥)
  | .inr e => (.inl i, ω.fn225 (s.x i e))

def eq21 [Fintype ρ] [Fintype κ] (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (E : Finset ℝ) (j : ℕ)
    (z : BoolAbbrevFinset E → StructVariableDef ρ κ I j) : ℚ :=
  open Classical in
  ∑ r, ∑ i, ∑ ω : CMFieldProperties I j, if z = absInlFalse4 s I E j r i ω then (s.v r i : ℚ) else 0

def absInlFalse6 (E : Finset ℝ) (j : ℕ) (L : ℝ) : BoolAbbrevFinset E → Plane
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[e * logRatio j, 0]

def absInlFalse5 (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (E : Finset ℝ) (j : ℕ) : BoolAbbrevFinset E → StructVariableDef ρ κ I j → ℝ
  | .inl false, (.inl i, _) => s.β i - logRatioDivMul (s.x i) I j
  | _, _ => 0

def cardMulSSup [Fintype ρ] [Fintype κ] {E : Finset ℝ} (φ : ImpFintypeImp (BoolAbbrevFinset E)) (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx)
    (j : ℕ) (L : ℝ) : ℝ :=
  Fintype.card ρ * (φ.sSupAbsExistsImpZero (eq21 s I E j) (absInlFalse5 s I E j) - L * (Real.log (Fintype.card ρ) + fn83 I j))

def fn242 : Filter (ℕ × ℕ) := atTop.curry (hyperfilter ℕ : Filter ℕ)

def Local2 (I : Finset BitIdx) (E : Finset ℝ) (x : VarPath BitIdx) : Prop := x.PosPath ∧ x.Tame I ∧ MemZeroLt x E

structure FinSystemZeroMassTotalOfEq (bool2 : Flat) where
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
  link : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (E : Finset ℝ),
    s.AndAnd (Local2 I E) →
    Tendsto (fun p : ℕ × ℕ => cardMulSSup (eqGtG_nonneg bool2.toImpZeroImp (absInlFalse6 E p.2 p.1)) s I p.2 p.1) fn242
      (𝓝 (finiteEqOfFinite F s))

end CoreLib.Networks
