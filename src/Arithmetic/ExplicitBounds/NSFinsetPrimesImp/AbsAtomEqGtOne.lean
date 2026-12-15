import Arithmetic.CoreLib.NSAbsFinEq.ContinuousEqGtEqEq
import Arithmetic.CoreLib.NSAbsFinEq.EqGtStepMul
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInPredAdd
import Arithmetic.CoreLib.JetTheory.AllAtoms
import Arithmetic.CoreLib.DegreeFn.MonotoneMulLog
import Arithmetic.CoreLib.GaussianRealZeroOneRealAbs
import Arithmetic.CoreLib.TopMemBot.PowMulRelStep
import Arithmetic.CoreLib.NSMemAnd.RelInclOfWindow
import Arithmetic.CoreLib.NSAbsFinEq.StructRepOne
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul
import Arithmetic.CoreLib.DegreeFn.OneNamespaceGlobalSystem
import Arithmetic.CoreLib.Place.OfDistLe
import Arithmetic.CoreLib.GlobalSystem.RelInclNe
import Arithmetic.CoreLib.ProjLine.IntegralIn

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSFinsetPrimesImp
open CoreLib CoreLib.NSAbsFinEq CoreLib.JetTheory MetricCone ModularVal
open CoreLib.NSAbsFinEq.ImpImp5 (fn191)

def fn209 (A : GlobalSystem) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ fn191 m, Real.log ℓ * NSMemAnd.relInclOfWindow ℓ (φ * m.factorization ℓ) U U'

def sumPrimesLog (A : GlobalSystem) (U U' : A.M.Sub Unit) : ℝ :=
  ∑' ℓ : Nat.Primes, Real.log ℓ * A.relInclOfToReal ℓ U U'

def absAtomEqGtOne {α : Type} : Term α → ℕ
  | .atom _ => 1
  | .sup x y => absAtomEqGtOne x + absAtomEqGtOne y
  | .inf x y => absAtomEqGtOne x + absAtomEqGtOne y

def absAtomEqGtAbs {α : Type} (g : α → ℝ) : Term α → ℝ
  | .atom a => g a
  | .sup x y => absAtomEqGtAbs g x + absAtomEqGtAbs g y
  | .inf x y => absAtomEqGtAbs g x + absAtomEqGtAbs g y

def absAtomEq (A : GlobalSystem) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : Term α → ℝ
  | .atom _ => 0
  | .sup x y => absAtomEq A P f x + absAtomEq A P f y + A.relInclOfToReal P (x.eval f) (y.eval f)
  | .inf x y => absAtomEq A P f x + absAtomEq A P f y + A.relInclOfToReal P (x.eval f) (y.eval f)

def GlobalSystemSubUnit : Prop := ∀ (A : GlobalSystem) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ fn209 A m φ U U' ∧ fn209 A m φ U U' ≤ Real.log m * φ * rel U U'

def GlobalSystemSubUnitZeroLe : Prop :=
  ∀ (A : GlobalSystem) (m : ℕ) (φ : ℝ) (U U' arg6 : A.M.Sub Unit), 0 ≤ φ →
    fn209 A m φ U arg6 ≤ fn209 A m φ U U' + fn209 A m φ U' arg6

def GlobalSystemDegreeFnSub : Prop :=
  ∀ (A : GlobalSystem) (d : DegreeFn A) (U U' : A.M.Sub Unit), A.Struct70 U → A.Struct70 U' →
    0 ≤ sumPrimesLog A U U' ∧ sumPrimesLog A U U' ≤ 4 - d.deg U - d.deg U' ∧
    d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def GlobalSystemDegreeFnImp2 : Prop :=
  ∀ (A : GlobalSystem) (d : DegreeFn A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : Term α),
    x.AllAtoms (fun a => A.Struct70 (f a) ∧ -D ≤ d.deg (f a)) →
      A.Struct70 (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ absAtomEqGtOne x * (D + 4)

def PrimesImpZero : Prop :=
  ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
    ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def FinsetPrimesImp : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ),
  (∀ P ∈ s, 0 ≤ f P) → ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def GlobalSystemDegreeFnImpSubUnit : Prop :=
  ∀ (A : GlobalSystem) (d : DegreeFn A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : Term α),
    x.AllAtoms (fun a => A.Struct70 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ absAtomEqGtOne x * (4 + absAtomEqGtOne x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → absAtomEq A P f x ≤ absAtomEqGtOne x * η

def GlobalSystemDegreeFnPrimesSubUnit : Prop :=
  ∀ (A : GlobalSystem) (_ : DegreeFn A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.Struct70 U → A.Struct70 U' →
    spread (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.relInclOfToReal P U U' ∧
    spread (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.relInclOfToReal P U U'

def GlobalSystemDegreeFnPrimes : Prop :=
  ∀ (A : GlobalSystem) (_ : DegreeFn A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
    (V : α → (A.res P).M.Sub Unit) (x : Term α), x.AllAtoms (fun a => A.Struct70 (f a)) →
    spread (A.red P (x.eval f)) (x.eval V) ≤
      absAtomEqGtAbs (fun a => spread (A.red P (f a)) (V a)) x + absAtomEq A P f x

def GlobalSystemDegreeFnImp : Prop :=
  ∀ (A : GlobalSystem) (d : DegreeFn A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : Term α),
    x.AllAtoms (fun a => A.Struct70 (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ absAtomEqGtOne x * (4 + absAtomEqGtOne x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
        spread (A.red P (x.eval f)) (x.eval V) ≤
          absAtomEqGtAbs (fun a => spread (A.red P (f a)) (V a)) x + absAtomEqGtOne x * η

def ZeroLtImpAbsGaussianReal : Prop := ∀ (d b b' : ℝ), 0 < d →
  |gaussianRealZeroOneRealAbs d b - gaussianRealZeroOneRealAbs d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def ValLatticeRFiltrationGeZeroLt : Prop := ∀ (L : Type) [ValLattice L] (y : RFiltration L) (v : ℝ≥0), 0 < v →
  y.lawOn = ProbabilityTheory.gaussianReal 0 v →
    ∀ c : ℝ, val (y.step c) = gaussianRealZeroOneRealAbs (Real.sqrt v) c

def ValLatticeRFiltrationGe : Prop :=
  ∀ (L : Type) [ValLattice L] (x w : RFiltration L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
    w.lawOn = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
    spread (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def GlobalSystemPrimesRes : Prop :=
  ∀ (A : GlobalSystem) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ),
    0 < v → 0 < r → w.lawOn = ProbabilityTheory.gaussianReal 0 v →
    dist (A.pushforwardEqRes P y) w ≤ e →
    spread (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def GlobalSystemAndGlobalSystemAndGlobalSystem : Prop :=
  GlobalSystemSubUnit ∧ GlobalSystemSubUnitZeroLe ∧ GlobalSystemDegreeFnSub ∧ GlobalSystemDegreeFnImp2 ∧
    PrimesImpZero ∧ FinsetPrimesImp ∧ GlobalSystemDegreeFnImpSubUnit ∧ GlobalSystemDegreeFnPrimesSubUnit ∧ GlobalSystemDegreeFnPrimes ∧
    GlobalSystemDegreeFnImp ∧ ZeroLtImpAbsGaussianReal ∧ ValLatticeRFiltrationGeZeroLt ∧ ValLatticeRFiltrationGe ∧
    GlobalSystemPrimesRes

end ExplicitBounds2.NSFinsetPrimesImp
