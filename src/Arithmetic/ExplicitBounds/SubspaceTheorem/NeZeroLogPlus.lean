import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldKappaMulMulAdd
import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa7

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Arithmetic2

section Field
variable {F : Type} [Field F] [NumberField F]

structure InjInjectiveNumZeroNot_mem (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (f3 : InfinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ) (J : ℝ)
    (num : InfinitePlace F → Fin d)
    (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  logMaxLeOneAddOne2 : ∀ b i, NSFactPrimeField.logMaxOne (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  logMaxLeMulKappa11Add : ∀ ρ, NSFactPrimeField.logMaxOne (ε ρ) ≤ (2 * kappa11 N q d t + 1 / (2 * field25 N q d t)) * J
  logMaxLeMulKappa11Mul : NSFactPrimeField.logMaxOne θ ≤ 2 * kappa11 N q d t * J
  logMaxNumMulSumMul : ∀ w i b, NSFactPrimeField.logMaxOne (ε (num w) * ∑ j, B (f3 w) i j * y b j) ≤
    (2 * kappa11 N q d t + c w i + 1 / (2 * field25 N q d t)) * J
  logMaxNumMulLeMul : ∀ w, NSFactPrimeField.logMaxOne (ε (num w) * θ) ≤ (3 * kappa11 N q d t - kappa9MulSum q t
      (c w) + 1 / (2 * field25 N q d t)) * J
  logMaxSumPowMul : NSFactPrimeField.logMaxOne ((∑ ρ, ε ρ) ^ field25 N q d t * θ) ≤
    ((2 * kappa11 N q d t + 1 / (2 * field25 N q d t)) * field25 N q d t + 2 * kappa11 N q d t) * J
  sumPowMulNe : (∑ ρ, ε ρ) ^ field25 N q d t * θ ≠ 0
  mulKappa11MulAdd : ((d : ℝ) * (2 * kappa11 N q d t * field25 N q d t + kappa11 N q d t) -
      kappa9 N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * kappa8 N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ field25 N q d t * θ) : ℝ)|

structure NeZeroLogPlus (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : Fin q × Fin N → 𝓞 F) (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F)
    (A : Fin q → 𝓞 F) (M : ℤ) : Prop where
  neZero7 : M ≠ 0
  logPlusLe2 : Arithmetic2.logPlus M ≤ o
  neZero : ∀ g, u g ≠ 0
  powMulSumMul : ∀ f i b, (M : 𝓞 F) ^ mulAddOne8 N q t * ∑ j, B f i j * y b j = u (f, i) ^ mulAddOne8 N q t * y' (f, i, b)
  sumMulProdMemErase : ∑ f, A f * ∏ f' ∈ Finset.univ.erase f, ∏ i, u (f', i) ^ mulAddSubMulAdd N q t = (M : 𝓞 F) ^ kappa9MulMulAdd N q t
  logMaxLeMulAddMul : ∀ g, NSFactPrimeField.logMaxOne (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  logMaxLeMul2 : ∀ x, NSFactPrimeField.logMaxOne (y' x) ≤ mulKappa11Mul N q d t * J
  logMaxLeMul5 : ∀ g, NSFactPrimeField.logMaxOne (A g) ≤ mulKappa11Mul N q d t * J
  mul2 : kappa9 N q t * sumMemSum T a - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * kappa8
      N q * J ≤
    ∑ g, (mulAddSubMulAdd N q t : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|

structure NeLeNe (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N)
    (n2 : ℕ)
    (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ) : Prop where
  ne6 : j₁ ≠ j₂
  le25 : n2 ≤ d
  neZero5 : M₀ ≠ 0
  logPlusLe : Arithmetic2.logPlus M₀ ≤ o
  mulEqMul2 : (M₀ : 𝓞 F) * fn28 y j₁ = g * a
  mulAddMulEqMul : (M₀ : 𝓞 F) * (fn28 y j₂ + (n2 : 𝓞 F) * fn28 y j₁) = g * cc
  mulAddMulEq : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)
  neZero6 : g ≠ 0
  neZero2 : cc ≠ 0
  h_pos : 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h'
  h_le : h' ≤ N
  logMaxLeOneAddOne3 : NSFactPrimeField.logMaxOne a ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  logMaxLeOneAddOne : NSFactPrimeField.logMaxOne cc ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  logMaxLeMul : NSFactPrimeField.logMaxOne g ≤ N * J
  logMaxLeMul3 : NSFactPrimeField.logMaxOne s₀ ≤ mulKappa11Mul N q d t * J
  logMaxLeMul4 : NSFactPrimeField.logMaxOne t₀ ≤ mulKappa11Mul N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|
end Field

def LeImpField17 (P1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (f3 : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) →
      (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ w i b, w (sumFinMul B (f3 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (P1 N q d t u : ℝ) * oneAddLog B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F),
        InjInjectiveNumZeroNot_mem N q d t B f3 y c J num ε θ

def LeImpField10 (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (f4 : FinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ f i, ∃ b, sumFinMul B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    sumMemSumMulLog T a ≤ 6 * (d : ℝ) * N * J →
    (∀ v ∈ T, ∀ i b, v (sumFinMul B (f4 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∀ b i, NSFactPrimeField.logMaxOne (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cN N q d t u : ℝ) * oneAddLog B ≤ J →
    (mulMulAddMul N q t : ℝ) * Real.log (prodMemAbsNorm T) ≤ J →
    ∃ (eq62 : Fin q × Fin N → 𝓞 F) (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F)
      (A : Fin q → 𝓞 F) (M : ℤ),
      NeZeroLogPlus N q d t B T a y ((cN N q d t u : ℝ) * oneAddLog B) J eq62 y' A M

def LeImpField11 (arg53 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, NSFactPrimeField.logMaxOne (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) → (arg53 N q d t u : ℝ) * oneAddLog B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      J / ((u : ℝ) + 1) < affineHeight2 ξ →
    ∃ (j₁ j₂ : Fin N) (n2 : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      NeLeNe N q d t u y ((arg53 N q d t u : ℝ) * oneAddLog B) J j₁ j₂ n2 M₀ a cc g s₀ t₀ h'

def LeImpOne9 : Prop :=
  ∀ (N q d t u : ℕ) (S E r3 r4 x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * kappa11 N q d t * field25 N q d t + kappa11 N q d t) - kappa9 N q t * S - d * N * kappa8 N
        q - d) * J ≤ r3 →
    kappa9 N q t * E - kappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * kappa8 N q * J ≤ r4 →
    r3 + r4 ≤ x →
    0 ≤ absZeroEq24 N q d t u 0 0 ∧ absZeroEq24 N q d t u 0 0 + 1 / (addMulAddAddMulAddAdd N q d t u : ℝ) ≤ absZeroEq13 N q d t u 0 * (x / J)

def LeImpOneLeImp : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h' →
      h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ absZeroEq24 N q d t u h' j ∧ absZeroEq24 N q d t u h' j + 1 / (addMulAddAddMulAddAdd N q d t u : ℝ) ≤
          absZeroEq13 N q d t u j * (x / J)

def addMulAddAddMulAdd (P1 cN arg53 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (kappa9MulMulAdd N q t + mulAddOne8 N q t + field25 N q d t * d + d + 4) * (P1 N q d t u + cN N q d t u + arg53 N q d t u + 1)

def ImpLeImpImpLeImpImp : Prop :=
  ∀ P1 cN arg53 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, LeImpField17 P1 → LeImpField10 cN → LeImpField11 arg53 → LeImpOne9 → LeImpOneLeImp →
    FieldNumberFieldFinrank29 → LeImpField7 (addMulAddAddMulAdd P1 cN arg53)

def mulAddOneMulField (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (field25 N q d t + 1) * kappa24 N d

def kappa26 (N q d t _u : ℕ) : ℕ :=
  kappa3 d * (2 + mulDefMulMul N q t * d + (d + 2) * kappa9MulMulAdd N q t * mulDefMulMul N q t + kappa9MulMulAdd N q t * mulDefMulMul N
      q t * d +
    mulDefMulMul N q t + mulAddOne8 N q t * mulDefMulMul N q t * d + mulAddOne8 N q t * d) + N + 1

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
