module

public import Arithmetic.CoreLib.NSAbsFinEq.AlgebraMapZModAlgebraicClosure
public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq
open MetricCone

section isUniform_zero
variable {A : GlobalSystem} (d : DegreeFn A) (R : UltrafilterFilterLeAtTopImp) (lam : ℕ → ℕ)

structure And2 (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.RangeStepFinite (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, ProjLine.IntegralIn (y i) (ρ i)) ∧
    (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).average) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
abbrev eqEq23 (A : GlobalSystem) := separationQuotientBddExistsNamespace R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
def Struct41 (y : ℕ → A.M.F) (x : eqEq23 R lam A) : Prop := And2 d R lam y ∧ ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
def Pred23 (a : ℝ≥0) : Set (eqEq23 R lam A) :=
  {x | ∃ y, Struct41 d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), ProjLine.IntegralIn (y i) ⌈(a : ℝ) * lam i⌉₊}
def Struct8 : Set (eqEq23 R lam A) := {x | ∃ y, Struct41 d R lam y x} ∩ closure (⋃ a, Pred23 d R lam a)
noncomputable def lam2 (x : eqEq23 R lam A) : ℝ :=
  sInf {r | ∃ y, Struct41 d R lam y x ∧ r = fn139 R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
def ExistsStructLam (x : eqEq23 R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, Struct41 d R lam y x ∧ (fun p => dist (A.pushforwardEqRes p.2 (y p.1)) (w p)) =o[R.comapEqGtOneDef] fun p => (lam p.1 : ℝ)
end isUniform_zero

structure ImpImp5 (R : UltrafilterFilterLeAtTopImp) where
  A : GlobalSystem
  d : DegreeFn A
  c₀ : ℝ
  hA : d.Struct65 c₀
  lam : ℕ → ℕ
  tendstoLamAtTop : Tendsto lam atTop atTop
  leLam : ∀ᶠ i in atTop, Real.log (R.J i) ≤ lam i
  atTopLamLe : ∀ᶠ i in atTop, (lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ)
  κ : ℝ
  κ₁ : ℝ
  zeroLt7 : 0 < κ
  imp4 : ℕ → ℝ
  imp8 : ℕ → ℝ
  tendstoEqGtImpDiv : Tendsto (fun i => imp4 i / (lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 κ)
  tendstoEqGt : Tendsto (fun i => imp8 i / lam i) (R.U : Filter ℕ) (𝓝 κ₁)
  ζ : ∀ p : ℕ × Nat.Primes, Struct71 (p := p.2) (A.res p.2) R.n
  addFintype : ∀ᶠ p in R.comapEqGtOneDef, AddFintypeDecidableEq (ζ p) (imp4 p.1) (imp8 p.1) (lam p.1)
  field123 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin R.n → ℝ≥0) (k : ℕ) (ε : ℝ), α ≠ γ →
    field33 (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < ε →
    ∀ᶠ p in R.comapEqGtOneDef, Pred40 (ζ p) (imp4 p.1) α γ a k (ε * (lam p.1 : ℝ) ^ 2)
  lift : ∀ z, R.FilterLeAnd z → ∀ j : Fin R.n, ∃ (L : impOmegaImp) (y : ℕ → A.M.F) (E : _), R.Pred45 L z ∧ And2 d R lam y ∧
    fn139 R.U (fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.fn65 z ∧ R.IsUniformEqGtAnd (fun _ : Unit => L) E ∧
    (fun p => dist (A.pushforwardEqRes p.2 (y p.1)) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.comapEqGtOneDef] fun p => (lam p.1 : ℝ)

end CoreLib.NSAbsFinEq
