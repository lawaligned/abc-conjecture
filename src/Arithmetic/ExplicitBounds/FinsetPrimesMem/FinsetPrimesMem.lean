import Arithmetic.ExplicitBounds.OmegaImpVariable
import Arithmetic.ExplicitBounds.ScaleStructLogLe.IccPowMul
import Arithmetic.CoreLib.ModP.ToInt
import Arithmetic.CoreLib.NSAbsFinEq.OneDivLeLog
import Arithmetic.CoreLib.NSAbsFinEq.SingleEqCompOnly
import Arithmetic.CoreLib.NSAbsFinEq.AddFintypeSumMemPow
import Arithmetic.CoreLib.JetTheory.ActSysActionStruct

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone

structure FinsetPrimesMem {A : GlobalSystem} (d : DegreeFn A) (n : ℕ) where
  field105 : ℝ
  structField : d.Struct65 field105
  fn268 : Finset Nat.Primes
  field75 : ℕ
  field93 : ℝ
  memFieldLe : ∀ P ∈ fn268, field75 ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ field93
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  zeroLe5 : 0 ≤ κ
  field21 : ℝ
  eq32 : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n
  field128 : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n
  memAddFintypeLam : ∀ P ∈ fn268, AddFintypeDecidableEq (eq32 P) κ κ₁ lam
  memFintypeDecidableEq2 : ∀ P ∈ fn268, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → Omega → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    IsUniform (fun ω α => E α ω) → eq32 P (fun α ω => β α * E α ω) a = eq32 P E a
  isExact : ∀ P ∈ fn268, JetTheory.Struct18 (field128 P) κ'
  memFintypeDecidableEq : ∀ P ∈ fn268, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → Omega → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    IsUniform (fun ω α => E α ω) → dist (field128 P E a) (eq32 P E a) ≤ field21 * ∑ q, (a q : ℝ)
  field22 : ℕ → ℝ → ℝ
  field123 : ∀ P ∈ fn268, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → field33 (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ field75 → Pred40 (eq32 P) κ α γ a k (field22 k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  memSizesZero : ∀ z ∈ sizes, 0 ≤ z
  field43 : ℕ
  field37 : ℝ
  field36 : ℝ
  field26 : ℝ
  field111 : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.RangeStepFinite (lift z j) ∧ ProjLine.IntegralIn (lift z j) field43 ∧
    d.D (lift z j) ≤ (1 + field37) * ((j : ℕ) + 1) * κ * z + field36 ∧
    ∀ P ∈ fn268, ∃ E, IsUniformEqGt ((P : ℕ) ^ n) (fun _ : Unit => ModP.toIntCoordOfMul z 0) E field111 ∧
      dist (A.pushforwardEqRes P (lift z j)) (eq32 P E (Pi.single ((), j) 1)) ≤ field26
  field9 : ℕ
  threshold : ℝ
  η : ℝ
  oneLeField : 1 ≤ field9
  zeroLt9 : 0 < η

namespace FinsetPrimesMem
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n)

def Pred65 (y : A.M.F) : Prop := A.RangeStepFinite y ∧ ProjLine.IntegralIn y S.field9 ∧ d.D y ≤ S.threshold

def mulThresholdAdd : ℝ := 4 * (S.threshold + S.field105 * (S.field9 : ℝ) ^ 2) / S.η

def sqrtMulField : ℝ := √(8 * S.field9 * S.η)

def mulLamMul (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.field93))

def ExistsFinsetPrimesCardLe (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.fn268, P ∉ B → q P

end FinsetPrimesMem

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ}

structure PowDivLe (S : FinsetPrimesMem d n) (b : ℕ) (J t : ℝ) : Prop where
  powDivLe : J ^ 9 / 2 ≤ S.fn268.card
  memPowLe : ∀ P ∈ S.fn268, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  field75 : J ^ 10 ≤ S.field75
  field93 : S.field93 = 11 * t
  field105 : S.field105 ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  powDivLeAnd : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧
    S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  field21 : 0 ≤ S.field21 ∧ S.field21 ≤ √(2 * n) * S.lam / t ^ 2
  field22 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.field22 k s ∧ S.field22 k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  field43 : (S.field43 : ℝ) ≤ t ^ (b + 5)
  field37 : S.field37 = 3 / √(t)
  field36 : 0 ≤ S.field36 ∧ S.field36 ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  field26 : S.field26 ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  field111 : 0 ≤ S.field111 ∧ S.field111 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  field9 : S.field9 = ⌊J ^ (1 / 4 : ℝ)⌋₊
  threshold : S.threshold = J ^ 3
  η : S.η = J⁻¹ ^ 2

end ExplicitBounds2
