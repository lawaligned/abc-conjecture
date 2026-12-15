import Arithmetic.G.EqGtDep
import Arithmetic.CoreLib.SubUnitFintype.SubUnitFintype
import Arithmetic.ExplicitBounds.NSFinsetPrimesImp.AbsAtomEqGtOne
import Arithmetic.ExplicitBounds.NSEqGtExists.SumMulEqMin

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone

structure LevelDefImp {A : GlobalSystem} (d : DegreeFn A) (n : ℕ) where
  level : FinsetPrimesMem d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  field79 : ℝ
  field50 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def eqGtDef {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → omegaImpVariable) : τ → omegaImpVariable :=
  fun β ω => φ (fun α => Z α ω) β

def addSumEq {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ)
    (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0

def InjectiveAndNe {B σ : Type} (top bot : B → σ) : Prop :=
  Function.Injective top ∧ ∀ β β', top β ≠ bot β'

def Pred61 {A : GlobalSystem} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → omegaImpVariable)
    (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : RenamingGroup, Pred48 (permuteDefUpdateEq g Z) (eqGtDef φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace LevelDefImp
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (K : LevelDefImp d n)

def lamDefEq : ℝ := K.level.lam

def fn171 (i : ℕ) : ℝ := K.level.lam / (K.Q : ℝ) ^ i

def divPowDef : ℝ := K.J / (K.Q : ℝ) ^ 13

def sqrtDefEq : ℝ := √K.level.κ'

def RangeStepAndIntegralIn (c : ℕ) (y : A.M.F) : Prop :=
  A.RangeStepFinite y ∧ ProjLine.IntegralIn y (c * K.ρ) ∧ d.D y ≤ c * K.D₀

def IntegralInAndLe (y : A.M.F) : Prop := ProjLine.IntegralIn y K.ρ₀ ∧ d.D y ≤ K.D₁

def AndIntegralInPow (y : A.M.F) : Prop :=
  A.RangeStepFinite y ∧ ProjLine.IntegralIn y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀

def AndLevelMul {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → omegaImpVariable) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.RangeStepAndIntegralIn c y ∧ NSEqGtExists.Pred52 K.level Z a y e (i * K.π) (c * K.μ)

def sumTotalOfEq {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, NSAbsFinEq.totalOf n K.level.κ (fun j => a (α, j)) * z α

structure LeZeroLt : Prop where
  le7 : 100 ≤ K.Q
  zeroLt2 : 0 < n
  le19 : n ≤ K.Q
  le9 : (K.Q : ℝ) ^ 60 ≤ K.J
  powLeLamDef : (K.Q : ℝ) ^ 60 ≤ K.lamDefEq
  powDivLeAnd : K.lamDefEq ^ 2 / 3 ≤ K.level.κ ∧ K.level.κ ≤ K.level.κ' ∧
    K.level.κ' ≤ 2 / 5 * K.lamDefEq ^ 2
  zeroLeField : 0 ≤ K.level.field21 ∧ K.level.field21 * (K.Q : ℝ) ^ 2 ≤ K.fn171 60
  trace : K.level.sqrtMulField ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.level.η ≤ 1 / (K.Q : ℝ) ^ 60
  mul_mul_add : 2 * K.level.field105 * (K.level.field9 : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.level.field9 ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.level.threshold ∧
      K.J ≤ K.D₀ ∧
    K.lamDefEq ≤ K.ρ
  zeroLeMulThreshold : 0 ≤ K.level.mulThresholdAdd ∧ K.level.mulThresholdAdd ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.level.η * K.μ
  le_mul_pow_mul_and : (K.Q : ℝ) ^ 60 * K.μ < K.level.fn268.card
  zeroLtAnd : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.field79) ≤ K.π ∧
    (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.field93 - K.field79) ≤ K.π
  field165 : 0 ≤ K.field79 ∧ 0 ≤ K.level.field93 ∧ K.field79 + K.level.field93 ≤ K.J / (K.Q
      : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.field79 ≤ K.field50 ∧ K.field50 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  mem7 : K.field79 ∈ K.level.sizes ∧
    ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.field50 + i * K.divPowDef ∈ K.level.sizes
  field147 : ∀ P ∈ K.level.fn268, K.lamDefEq ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def FintypeDecidableEqImp3 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → omegaImpVariable) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ LocAndISup (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 →
    ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
    ∃ y, K.IntegralInAndLe y ∧ K.AndLevelMul Z a y (K.fn171 60) 100 1 ∧
      d.D y ≤ K.sumTotalOfEq z a + K.fn171 60 * K.lamDefEq * K.J

structure ZeroLeCard {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → omegaImpVariable) (z : σ → ℝ)
    (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) : Prop where
  locAnd : LocAndISupMapEqEq Z z 0
  le24 : ∀ δ, K.field79 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  field32 : z γ + K.field79 ≤ z α
  field125 : K.IntegralInAndLe y
  rep : K.AndLevelMul Z a y (K.fn171 60) 100 1
  fieldEqGtEqGt : field33 (fun j => a (α, j)) fun j => a (γ, j)
  sum_le : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28

def FintypeDecidableEqImpFinImp : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → omegaImpVariable) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.ZeroLeCard Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J →
      K.AndLevelMul (updateEqGt Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.fn171 60)) 98 2)
          ∧
    K.level.ExistsFinsetPrimesCardLe K.μ fun q => ∀ m : ℕ, dist ((A.pl q).eq55 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).eq55 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.fn171 60

def FintypeDecidableEqImp4 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → omegaImpVariable) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.ZeroLeCard Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.AndLevelMul (updateEqGt Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s)
        (K.k * (2 * K.fn171 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * NSFinsetPrimesImp.fn209 A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤
        K.k * d.D y - d.D (h 0) + K.J

structure LeZeroLevelDefDef : Prop where
  leZero3 : K.LeZeroLt
  fintypeDecidable3 : K.FintypeDecidableEqImp3
  fintypeDecidable2 : K.FintypeDecidableEqImpFinImp
  fintypeDecidable4 : K.FintypeDecidableEqImp4

end LevelDefImp

def divPowAdd (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2

open Classical in
def insertPowRange (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image
    fun i : ℕ => divPowAdd J t Q + i * (J / (Q : ℝ) ^ 13))

def levelEqPow {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) (b : ℕ) (J t : ℝ) (Q : ℕ)
    :
    LevelDefImp d n where
  level := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  field79 := t ^ 2
  field50 := divPowAdd J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122

structure NumLogLeLe {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) (b C : ℕ) (J t : ℝ)
    (Q : ℕ) : Prop where
  num : PowDivLe S b J t
  le24 : LogLeAnd n b C S.field105 J t
  le7 : 100 ≤ Q
  zeroLt2 : 0 < n
  le19 : n ≤ Q
  le6 : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = insertPowRange J t Q

end ExplicitBounds2.ZeroZero2
