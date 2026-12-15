module
public import Arithmetic.CoreLib.ModP.BasisVec
public import Arithmetic.CoreLib.ModP.CurveReduction
public import Arithmetic.CoreLib.NSAbsFinEq.AlgebraMapZModAlgebraicClosure

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone Convexity ModP

section Modules
variable {p m : ℕ}

abbrev Struct50 (p m : ℕ) : Type := Submodule (ZMod (p ^ (m + 1))) (VecPow p m)

def AtTopBasisVecMem (N : Struct50 p m) : Prop := ∀ᶠ l in atTop, basisVec l ∈ N

def OrAtTopDef (N : Struct50 p m) : Prop := N.FG ∨ AtTopBasisVecMem N

def logbRelIndexToAddSubgroup (A B : Struct50 p m) : ℝ := Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)

def eqEq9 (g : fn85 p m) (N : Struct50 p m) : Struct50 p m := N.map g.1.toLinearMap

def addMul (a : VecPow p m) (j : ℕ) : Struct50 p m := Submodule.span _ {(p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a}

def fn264 (g : fn85 p m) {d : ℕ} (j : Fin d → ℕ) : Struct50 p m := ⨆ l : Fin d, addMul (ModP.absEqGt g l) (j l)

def field35 (g : fn85 p m) (d : ℕ) : Struct50 p m := Submodule.span _ (ModP.absEqGt g '' Set.Ici d)

def hyp (g : fn85 p m) (l : ℕ) : Struct50 p m := Submodule.span _ (ModP.absEqGt g '' {l}ᶜ)

def Struct42 (g : fn85 p m) (N : Struct50 p m) : Prop :=
  ∃ (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ (N = fn264 g j ∨ N = fn264 g j ⊔ field35 g d)

def AndLeOr (g : fn85 p m) (l : ℕ) (N : Struct50 p m) : Prop := (N.FG ∧ N ≤ hyp g l) ∨ (AtTopBasisVecMem N ∧ ModP.absEqGt g l ∈ N)

def spanAbsEqZero (g : fn85 p m) (s : ZMod (p ^ (m + 1))) : Struct50 p m :=
  Submodule.span _ {ModP.absEqGt g 0 + s • ModP.absEqGt g 1, (p : ZMod (p ^ (m + 1))) • ModP.absEqGt g 1}

end Modules

inductive Cone {L : Type} [ValLattice L] (gen : Set (RFiltration L)) : RFiltration L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

def Pred14 {L : Type} [ValLattice L] (y : RFiltration L) : Prop := y.lawOn = gaussianReal 0 (nrm y ^ 2).toNNReal

variable {p : ℕ} [Fact p.Prime]

open Classical in
def eqZeroFbar {M : FinSystem.{0} (Fbar p)} (a b c : M.F) (v : OnePoint (Fbar p)) : M.F :=
  if v = ((0 : Fbar p) : OnePoint (Fbar p)) then a else if v = ((1 : Fbar p) : OnePoint (Fbar p)) then b else c

open Classical in
def zeroFbarOnePoint (p : ℕ) [Fact p.Prime] : Finset (OnePoint (Fbar p)) :=
  {((0 : Fbar p) : OnePoint (Fbar p)), ((1 : Fbar p) : OnePoint (Fbar p)), OnePoint.infty}

structure MassTotalOfEq (m : ℕ) {M : FinSystem.{0} (Fbar p)} (κ : ℝ) (ζ : Struct50 p m → M.F) : Prop where
  mass : M.totalOf = 1
  pos : 0 < κ
  bot : ζ ⊥ = 0
  top : ζ ⊤ = 0
  mod : ∀ N N', OrAtTopDef N → OrAtTopDef N' → ζ N ⊞₂ ζ N' = ζ (N ⊔ N') ⊞₂ ζ (N ⊓ N')
  structImpInner_ : ∀ N N' : Struct50 p m, N.FG → N'.FG → inner_ (ζ N) (ζ N') = κ * logbRelIndexToAddSubgroup (N ⊓ N') ⊥
  inner_2 : ∀ N C : Struct50 p m, N.FG → AtTopBasisVecMem C → inner_ (ζ N) (ζ C) = -(κ * logbRelIndexToAddSubgroup N C)
  field168 : ∀ C C' : Struct50 p m, AtTopBasisVecMem C → AtTopBasisVecMem C' → inner_ (ζ C) (ζ C') = κ * logbRelIndexToAddSubgroup ⊤ (C ⊔ C')

structure MassTotal (m : ℕ) {M : FinSystem.{0} (Fbar p)} (κ : ℝ) (ζ : Struct50 p m → M.F) : Prop extends MassTotalOfEq m κ ζ where
  flat : ∀ g, ZeroMemSmulGeZero {y | Cone (ζ '' {N | Struct42 g N}) y}
  normal : ∀ g y, Cone (ζ '' {N | Struct42 g N}) y → Pred14 y
  base : ∀ g, zero7 p (zeroFbarOnePoint p) (eqZeroFbar (ζ (.span _ {ModP.absEqGt g 0})) (ζ (spanAbsEqZero g 1)) (ζ (.span _ {ModP.absEqGt g 1}))) =
    zero7 p (zeroFbarOnePoint p) (eqZeroFbar (ζ (spanAbsEqZero g 0)) (ζ (.span _ {ModP.absEqGt g 0 + ModP.absEqGt g 1})) (ζ (.span _ {ModP.absEqGt g 1})))
  zMod2 : ∀ g (s : ZMod p),
    frobLimit p (zeroFbarOnePoint p) (eqZeroFbar (ζ (.span _ {ModP.absEqGt g 0})) (ζ (spanAbsEqZero g 1)) (ζ (.span _ {ModP.absEqGt g 1}))) (ptEmb p s) =
      ζ (.span _ {ModP.absEqGt g 0, ModP.absEqGt g 1}) ⊞₂ ζ (spanAbsEqZero g s.val)

structure ActSysActionStruct (m : ℕ) (Ω : FinSystem.{0} (Fbar p)) (κ : ℝ) where
  act : FinSystem.SysAction (fn85 p m) Ω
  ζ : Struct50 p m → Ω.F
  field133 : MassTotal m κ ζ
  field157 : ∀ g N, OrAtTopDef N → act.unit2 g (ζ N) = ζ (eqEq9 g N)
  leAddOne : ∀ g l j, j ≤ m + 1 → ∃ (M : FinSystem.{0} (Fbar p)) (φ : Ω.toLatticeSystem.Hom M.toLatticeSystem) (h : FinSystem.FintypeSubDimOf φ) (o : M.F),
    RFiltration.Opposite (FinSystem.fn101 φ (h Unit) (ζ (addMul (ModP.absEqGt g l) j))) o ∧
    ∀ N, (∃ j' ≤ j, N = addMul (ModP.absEqGt g l) j') ∨ AndLeOr g l N →
      RFiltration.Pred64 (FinSystem.fn101 φ (h Unit) (ζ (addMul (ModP.absEqGt g l) j))) o (FinSystem.fn101 φ (h Unit) (ζ N))

variable [NeZero p] {W : ModPSystem p} {n : ℕ}

structure ImpFinSystemZero (ζ : NSAbsFinEq.Struct71 W n) (κ : ℝ) {σ : Type} (j : σ → ℕ) (E : σ × Bool → Omega → ZMod (p ^ n)) where
  Ω : σ → FinSystem.{0} (Fbar p)
  X : ∀ β, ActSysActionStruct (j β) (Ω β) κ
  φ : ∀ β, (Ω β).toLatticeSystem.Hom W.M.toLatticeSystem
  dimOf : ∀ β, FinSystem.FintypeSubDimOf (φ β)
  neImpImp : ∀ β β' N N', β ≠ β' → OrAtTopDef N → OrAtTopDef N' →
    inner_ (FinSystem.fn101 (φ β) (dimOf β Unit) ((X β).ζ N)) (FinSystem.fn101 (φ β') (dimOf β' Unit) ((X β').ζ N')) = 0
  zModPowFin : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    FinSystem.fn101 (φ β) (dimOf β Unit) ((X β).ζ (addMul (basisVec 0 + truncMod p (j β + 1) y • basisVec 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  finLeImp : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    FinSystem.fn101 (φ β) (dimOf β Unit) ((X β).ζ (addMul (basisVec 1) (i + 1))) = ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)

structure Struct18 (ζ : NSAbsFinEq.Struct71 W n) (κ : ℝ) : Prop where
  pos : 0 < κ
  zeta : ∃ κ₁ l, NSAbsFinEq.AddFintypeDecidableEq ζ κ κ₁ l
  normal : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a,
    IsUniform (fun ω α => E α ω) → Pred14 (ζ E a)
  blocks : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → Omega → ZMod (p ^ n)),
    (∀ β, j β < n) → IsUniform (fun ω α => E α ω) → Nonempty (ImpFinSystemZero ζ κ j E)

end CoreLib.JetTheory
