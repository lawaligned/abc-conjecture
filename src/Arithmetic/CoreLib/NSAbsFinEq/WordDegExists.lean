module

public import Arithmetic.CoreLib.NSAbsFinEq.Defs
public import Arithmetic.CoreLib.NSAbsFinEq.InnerEqInner
public import Arithmetic.CoreLib.NSAbsFinEq.UnitEqGtEqGt

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace CoreLib.NSAbsFinEq
open MetricCone

namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)

abbrev ImpImp2 : Type := ℕ → S.A.M.Sub Unit

theorem nonempty_struct4 : ∃ (N : Type) (_ : ValLattice N), Nonempty (ValLattice.Struct29 R.U (fun _ => S.A.M.Sub Unit) N) :=
  ValLattice.nonempty_struct4 R.U _ 1 fun _ => S.A.mass.le

def ValLatticeEqDef : Type := S.nonempty_struct4.choose

instance : ValLattice S.ValLatticeEqDef := S.nonempty_struct4.choose_spec.choose

def someAbbrevEqEq : ValLattice.Struct29 R.U (fun _ => S.A.M.Sub Unit) S.ValLatticeEqDef := S.nonempty_struct4.choose_spec.choose_spec.some

abbrev eqEq6 : LatticeHom S.ImpImp2 S.ValLatticeEqDef := S.someAbbrevEqEq.cls

theorem eq68 (T T' : S.ImpImp2) : S.eqEq6 (T ⊔ T') = S.eqEq6 T ⊔ S.eqEq6 T' := S.eqEq6.map_sup' _ _

theorem eq65 (T T' : S.ImpImp2) : S.eqEq6 (T ⊓ T') = S.eqEq6 T ⊓ S.eqEq6 T' := S.eqEq6.map_inf' _ _

def eqOne3 (T : S.ValLatticeEqDef) : S.ImpImp2 := (S.someAbbrevEqEq.surj T).choose

theorem eqEq_eqOne_eq (T : S.ValLatticeEqDef) : S.eqEq6 (S.eqOne3 T) = T := (S.someAbbrevEqEq.surj T).choose_spec

def lamGeZero (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i

def eqEq (x : S.X) : RFiltration S.ValLatticeEqDef := S.someAbbrevEqEq.eq25 (S.lamGeZero (S.rep x))

structure WordDegExists (T : S.ImpImp2) : Prop where
  word : ∀ i, S.A.Struct70 (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)

def lamGeZeroSmulIndic (T : S.ImpImp2) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • RFiltration.indic (T i)).aux30 (-(⌊(S.lam i : ℝ) * FinSystem.dimOf (T i)⌋ : ℤ))

open Classical in
def absExistsZero (T : S.ImpImp2) : S.X := if h : ∃ x : S.X, S.Struct41 (S.lamGeZeroSmulIndic T) x.1 then h.choose else 0

def fn179 (T : S.ImpImp2) : ℝ := fn139 R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)

abbrev P₀ (R : UltrafilterFilterLeAtTopImp) : fn3 := .inf (u₀ R)

def fieldDefAddAbs (x z : S.X) : ℝ := S.eq27.field5 (P₀ R) x (S.eq27.ν (P₀ R) z)

def addAbsExistsDef (z : S.X) (T : S.ImpImp2) : ℝ := S.fn179 T + S.fieldDefAddAbs (S.absExistsZero T) z

def Pred31 (z : S.X) (T : S.ImpImp2) : Prop := S.WordDegExists T ∧ S.addAbsExistsDef z T = 0

def eqGtSum (T T' : S.ImpImp2) : ℝ :=
  fn139 R.U fun i => (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.relInclOfToReal ℓ (T i) (T' i)) / (S.lam i * R.J i)

def sumMemLogMulRel (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ fn191 m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.inclOf ℓ U) ((S.A.pl ℓ).T.window (φ * m.factorization ℓ) (S.A.inclOf ℓ U'))).toReal

def fn115 (u : ℕ → ℕ) (g : ℝ) (T T' : S.ImpImp2) : ℝ :=
  fn139 R.U fun i => S.sumMemLogMulRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)

abbrev PrimesResSub : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit

structure WordDegTendstoPrimes (T : S.ImpImp2) (V : S.PrimesResSub) : Prop where
  tm : S.WordDegExists T
  imp2 : Tendsto (fun p : ℕ × Nat.Primes => ModularVal.spread (S.A.red p.2 (T p.1)) (V p)) R.comapEqGtOneDef (𝓝 0)

end ImpImp5

def StepLeStep {L : Type*} [ValLattice L] (y y' : RFiltration L) : Prop := ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a

end CoreLib.NSAbsFinEq
