import Arithmetic.ExplicitBounds.ZeroZero.LamDefEq
import Arithmetic.CoreLib.NSAbsFinEq.DistUpdatePowLe
import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.SubLogMul
import Arithmetic.ExplicitBounds.NSEqGtImp.GlobalSystemDegreeFnFinsetPrimes

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure ZeroLtDep (K : LevelDefImp d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  zeroLtDep : ∀ l, 0 < dep l ∧ dep l ≤ n
  leOne : ∀ l, τ l ≤ 1
  cardStructDep : Fintype.card (Struct4 dep) ≤ K.Q

def eqLtOneZeroSection {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 :=
  if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section Sec23
variable (K : LevelDefImp d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

abbrev StructDepFin : Type := Struct4 dep × Fin (K.Q ^ 13 + 1)

abbrev DepBoolDep : Type := StructDepFin K dep ⊕ bool dep

def mulPowAdd (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1

def eq4 (β : Struct4 dep) : ℕ → DepBoolDep K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)

def absInlEq20 : DepBoolDep K dep → ℝ
  | .inl x => K.field50 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.divPowDef
  | .inr (_, false) => K.field50
  | .inr (_, true) => K.field79

def oneAddOneLeMulPow (x : StructDepFin K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ mulPowAdd K τ (G.Struct4.eq38 x.1.1) then
    eqLtOneZeroSection (G.Struct4.eq40 x.1.1) ((x.1.2 : ℕ) + 1) x.2
  else 0

def absInlEqGtDep : DepBoolDep K dep × Fin n → ℝ≥0
  | (.inl x, j) => oneAddOneLeMulPow K dep τ (x, j)
  | (.inr _, _) => 0

def absInlEqGtOneAdd : DepBoolDep K dep × Fin n → ℝ≥0
  | (.inl x, j) => oneAddOneLeMulPow K dep τ (x, j)
  | (.inr (β, false), j) => eqLtOneZeroSection (G.Struct4.eq40 β) 0 j
  | (.inr (_, true), _) => 0

def absFalseEqGtDep : bool dep → DepBoolDep K dep
  | (β, false) => eq4 K dep β (mulPowAdd K τ (G.Struct4.eq38 β))
  | (β, true) => .inr (β, true)

def absTrueEq (ω : ι → ℝ≥0) : bool dep × Fin n → ℝ≥0
  | ((β, true), j) =>
    if ω (G.Struct4.eq38 β) = τ (G.Struct4.eq38 β) then eqLtOneZeroSection (G.Struct4.eq40 β) (mulPowAdd K τ (G.Struct4.eq38 β)) j
    else 0
  | ((_, false), _) => 0

def absInlEq22 (ω : ι → ℝ≥0) : DepBoolDep K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => absTrueEq K dep τ ω (x, j)

def eqGt11 (u : ℤ) (v : DepBoolDep K dep → ℤ) : DepBoolDep K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ mulPowAdd K τ (G.Struct4.eq38 x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (eq4 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

def addSumStructDepEqGt (z : ι → ℤ) : (DepBoolDep K dep → ℤ) → DepBoolDep K dep → ℤ :=
  addSumEq (fun β : Struct4 dep => absFalseEqGtDep K dep τ (β, false)) (fun β => .inr (β, true))
    fun β => z (G.Struct4.eq38 β)

def addSumStructDep (y : ι → ℤ) : (DepBoolDep K dep → ℤ) → DepBoolDep K dep → ℤ :=
  addSumEq (fun β : Struct4 dep => (Sum.inr (β, false) : DepBoolDep K dep)) (fun β => .inr (β, true))
    fun β => y (G.Struct4.eq38 β)

structure FinsetCoordIdxFinset where
  I : Finset CoordIdx
  I' : Finset CoordIdx
  Z : DepBoolDep K dep → omegaImpVariable
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  field101 : Disjoint I I'
  dependsOnInlSet : ∀ x, DependsOn (Z (.inl x)) (I : Set CoordIdx)
  dependsOnInrSet : ∀ x, DependsOn (Z (.inr x)) (I' : Set CoordIdx)
  locAnd : LocAndISupMapEqEq Z (absInlEq20 K dep) 0
  locAndCompAbsFalse : LocAndISupMapEqEq (Z ∘ absFalseEqGtDep K dep τ) (absInlEq20 K dep ∘ absFalseEqGtDep K dep τ) 0
  andLevelCompInl : K.AndLevelMul (Z ∘ Sum.inl) (oneAddOneLeMulPow K dep τ) y₀ (K.fn171 60) 100 1
  andLevelAbsInlDep : K.AndLevelMul Z (absInlEqGtDep K dep τ) y₀ (K.fn171 60) 100 1
  integralInAndAndLevel : K.IntegralInAndLe yp ∧ K.AndLevelMul Z (absInlEqGtOneAdd K dep τ) yp (K.fn171 60) 100 1
  andLevelCompAbsFalse : ∀ ω, K.AndLevelMul (Z ∘ absFalseEqGtDep K dep τ) (absTrueEq K dep τ ω) (Θ ω) (K.fn171 60) 100 1
  andLevelAbsInlDepOne : ∀ ω, K.AndLevelMul Z (absInlEq22 K dep τ ω) (Θ ω) (K.fn171 60) 100 1

variable {K dep τ}

def FinsetCoordIdxFinset.fn116 (R : FinsetCoordIdxFinset K dep τ) : bool dep → omegaImpVariable := R.Z ∘ absFalseEqGtDep K dep τ

def FinsetCoordIdxFinset.fn77 (R : FinsetCoordIdxFinset K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q :=
  (A.pl q).eq55 ((m : ℝ≥0) • R.y₀)

def FinsetCoordIdxFinset.geZeroSmul (R : FinsetCoordIdxFinset K dep τ) (q : Nat.Primes) (m : ℕ)
    (ω : ι → ℝ≥0) : A.X q :=
  (A.pl q).eq55 ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))

structure MemPosZero (R : FinsetCoordIdxFinset K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.level.fn268
  pos : 0 < m
  lo : K.divPowDef - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.divPowDef - K.field79
  step : ∀ (β : Struct4 dep) (i : ℕ), i + 1 ≤ mulPowAdd K τ (G.Struct4.eq38 β) →
    Pred61 (A := A) (q := q) R.Z ((A.pl q).eq55 ((m : ℝ≥0) • R.yp))
      (fun v => Function.update v (eq4 K dep β (i + 1))
        (v (eq4 K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (eq4 K dep β i)))
      (K.π / (K.Q : ℝ) ^ 20) (m * K.fn171 59)

def FinsetCoordIdxFinset.AlongPowGe (R : FinsetCoordIdxFinset K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.along q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η

def FinsetCoordIdxFinset.EqGtDepPow (R : FinsetCoordIdxFinset K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  Pred61 R.Z (R.fn77 q m) (eqGt11 K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4)
    (m * (2 * (K.Q : ℝ) ^ 2 * K.lamDefEq))

end Sec23

section Laws
variable (K : LevelDefImp d n) {dep : ι → ℕ} (q : Nat.Primes) (f3 : ι → ℕ) (Λ : A.X q)
  (F : bool dep → omegaImpVariable)

def AbsLePow (z : ι → ℤ) : Prop :=
  ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ f3 l * Real.exp (K.J / (K.Q : ℝ) ^ 12)

def ExistsImpAbs (z : ι → ℤ) : Prop :=
  ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
    z = fun l => y l * ((q : ℕ) : ℤ) ^ f3 l

def LogMulDist : Prop := Real.log (q : ℕ) * dist Λ PosPath.o ≤ (K.Q : ℝ) ^ 8 * K.lamDefEq * K.J

def AndIntegralImpZero : Prop :=
  ∀ (y : A.M.F) (e : ℝ), K.AndIntegralInPow y → 0 ≤ e →
    NSEqGtImp.EqGtImp K.level F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
    -NSGlobalSystemDegree.subLogMul d q Λ y ≤ K.fn171 10 * K.J * nrm y.average2 + (K.Q : ℝ) ^ 11 *
        K.lamDefEq * K.J * e +
      K.fn171 40 * K.J

def StructDepImp (existsFinImpLeAdd : bool dep → ℝ) : Prop :=
  ∀ (N : ℕ) (s t : Struct4 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    K.AndLevelMul F ((N : ℝ≥0) • G.wt dep s t) y (N * K.fn171 50) 10 (K.Q ^ 10) →
    N * (K.sumTotalOfEq existsFinImpLeAdd (G.wt dep s t) - K.fn171 9 * K.lamDefEq * K.J) ≤
      Real.log (q : ℕ) * (A.pl q).b y Λ

def ExistsImpImpExists : Prop :=
  ∀ z, ExistsImpAbs K q f3 z → ∃ h : RenamingGroup,
    Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.fn171 10 * K.J ∧ Pred48 (permuteDefUpdateEq h F) (G.absEqGt dep z
        F) K.π

def AndLevelDepZero (ω : ι → ℝ≥0) (p : A.X q) : Prop :=
  ∀ x : A.M.F, K.AndLevelMul F (G.wt dep 0 fun β => ω (G.Struct4.eq38 β)) x (K.fn171 50) 10 (K.Q ^ 10) →
    Real.log (q : ℕ) * dist p Λ ≤ K.J * (nrm x.average2 + K.fn171 10) ∧ ∀ v : A.M.F,
      Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * inner_ v.average2 x.average2 - K.fn171 10 * K.J * nrm v.average2 ≤
        Real.log (q : ℕ) * (A.pl q).b v p

end Laws

structure PrimesFrameDep (K : LevelDefImp d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  frame : bool dep → omegaImpVariable
  boolDepImp : bool dep → ℝ
  imp6 : ι → ℕ
  move : (ι → ℤ) → RenamingGroup
  mem : q ∈ K.level.fn268
  fn269 : (A.pl q).fn269 Λ = 0
  locAnd : LocAndISupMapEqEq frame boolDepImp 0
  size : ∀ α, boolDepImp α ∈ K.level.sizes ∧ K.field79 ≤ boolDepImp α
  field32 : ∀ β, boolDepImp (β, true) + K.field79 ≤ boolDepImp (β, false)
  mulLeImp : ∀ l, τ l * K.J ≤ imp6 l * Real.log (q : ℕ) ∧
    imp6 l * Real.log (q : ℕ) ≤ 2 * K.J
  move_eq : move 0 = 1
  field144 : ∀ z, AbsLePow K q imp6 z →
    Pred48 (permuteDefUpdateEq (move z) frame) (G.absEqGt dep z frame) K.π
  subLe : LogMulDist K q Λ
  top : AndIntegralImpZero K q Λ frame
  mul2 : StructDepImp K q Λ frame boolDepImp
  small : ExistsImpImpExists K q imp6 Λ frame

def absFalseEqGtEq {dep : ι → ℕ} {N : ℕ} (q : ℕ) (f3 : ι → ℕ) (z : ι → ℤ)
    (E : bool dep → Omega → ZMod N) : bool dep → Omega → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.Struct4.eq38 β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ f3 (G.Struct4.eq38 β) * E (β, true) ω

abbrev primesImpOmega (A : GlobalSystem) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → Omega → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit

def LeOneAnd {dep : ι → ℕ} (s t : Struct4 dep → ℝ≥0) : Prop :=
  (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace PrimesFrameDep
variable {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimesFrameDep K dep τ)

abbrev Pred6 (z : ι → ℤ) : Prop := AbsLePow K a.q a.imp6 z

def ExistsEqZero (ω : ι → ℝ≥0) : Prop :=
  ∃ p : A.X a.q, (A.pl a.q).fn269 p = 0 ∧ AndLevelDepZero K a.q a.Λ a.frame ω p ∧
    ∀ z, a.Pred6 z → (∀ l, ω l ≠ τ l → z l = 0) →
      Real.log (a.q : ℕ) * dist (a.move z • p) p ≤ K.fn171 10 * K.J

def PredAndLeOne (x : G.StructImpGeZero dep (ι → ℤ)) : Prop := a.Pred6 x.y ∧ LeOneAnd x.s x.t

def def3 (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := NSGlobalSystemDegree.def3 d a.q (a.move z •
    a.Λ) T

def absFalseDepStep (z : ι → ℤ) (s t : Struct4 dep → ℝ≥0) (b : ℝ) : primesImpOmega A n (bool dep) :=
  fun P E => (K.level.field128 P (absFalseEqGtEq a.q a.imp6 z E) (G.wt dep s t)).step b

def Pred46 (T : A.M.Sub Unit) (U : primesImpOmega A n (bool dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.Struct70 T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.level.ExistsFinsetPrimesCardLe (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, IsUniformEqGt ((P : ℕ) ^ n) a.frame E (90 * K.π) → ModularVal.spread (A.red P T) (U P E) ≤ ϱ

def MemNeImpIsUniformEq (U : primesImpOmega A n (bool dep)) : Prop :=
  ∀ P ∈ K.level.fn268, P ≠ a.q → ∀ E, IsUniform (fun ω α => E α ω) →
    ∀ h : RenamingGroup, (∀ α, permute h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E

structure RepStructDep where
  rep : (Struct4 dep → ℝ≥0) → (Struct4 dep → ℝ≥0) → A.M.F
  level : (Struct4 dep → ℝ≥0) → (Struct4 dep → ℝ≥0) → ℝ → ℤ
  rangeStepRep : ∀ s t, A.RangeStepFinite (rep s t)
  rep_spec : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.IntegralInAndLe (rep s t) ∧
    K.AndLevelMul a.frame (G.wt dep s t) (rep s t) (K.fn171 60) 100 1 ∧
    d.D (rep s t) ≤
      K.sumTotalOfEq a.boolDepImp (G.wt dep s t) + K.fn171 60 * K.lamDefEq * K.J ∧
    nrm (rep s t).average2 ≤ K.Q * K.lamDefEq ∧
    NSGlobalSystemDegree.subLogMul d a.q a.Λ (rep s t) ≤ 2 * K.fn171 9 * K.lamDefEq * K.J
  mulSqrtDefLe : ∀ s t b, b * K.sqrtDefEq ≤ level s t b ∧
    level s t b ≤ b * K.sqrtDefEq + 2 * K.fn171 4
  leOneAnd : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    -(K.fn171 4 * K.J) ≤ NSGlobalSystemDegree.def3 d a.q a.Λ ((rep s t).step (level s t b))

variable {a}

def RepStructDep.moveRepStep (V : a.RepStructDep) (x : G.StructImpGeZero dep (ι → ℤ)) : A.M.Sub Unit :=
  NSGlobalSystemDegree.appUnitDef A (a.move x.y) ((V.rep x.s x.t).step (V.level x.s x.t x.β))

def RepStructDep.levelPrimesFrameZeroZero (V : a.RepStructDep) (x : G.StructImpGeZero dep (ι → ℤ)) :
    primesImpOmega A n (bool dep) :=
  a.absFalseDepStep x.y x.s x.t (V.level x.s x.t x.β)

end PrimesFrameDep

end ExplicitBounds2.ZeroZero2
