import Arithmetic.ExplicitBounds.NSZeroLeOne.Defs
import Arithmetic.NSFactPrimeField.FinPowAddOneNamespace

section

noncomputable section

namespace ExplicitBounds2.NSZeroLeOne

open _root_.NumberField Module
open CoreLib.JetTheory.NSCoprime (ex)

structure FinPowAdd (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  finPowAdd : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  finPowAddOneImp : Fin (r ^ 2 + 1) → 𝓞 F
  field57 : ℤ
  nb : ℤ
  field82 : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  field77 : ℤ
  field80 : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  fieldMulEqProdFinPow : (field57 : 𝓞 F) * a = (∏ j, finPowAdd j ^ ex r j) * a₂
  mulSubEq : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  fieldMulEq : (field82 : 𝓞 F) * c = (∏ j, finPowAddOneImp j ^ ex r j) * c₂
  eα : ζ * α = field77
  eβ : ξ * β = field80
  mulAddMul9 : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : field57 ≠ 0 ∧ nb ≠ 0 ∧ field82 ≠ 0 ∧ field77 ≠ 0 ∧ field80 ≠ 0 ∧ M₀ ≠ 0

namespace FinPowAdd

variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : FinPowAdd F r)

def powMulPow2 : ℤ := R.field77 ^ r * R.field80 ^ r * R.field57 * R.nb * R.field82

def rescaleBy : ℤ := R.M₀ * R.powMulPow2

def prodPowDefProdPowEq : 𝓞 F := ∏ j, R.finPowAdd j ^ ex r j

def prodPowDef : 𝓞 F := ∏ j, R.ub j ^ ex r j

def prodPowDefEqPow : 𝓞 F := ∏ j, R.finPowAddOneImp j ^ ex r j

def powMulPow4 : 𝓞 F := R.ζ ^ r * (R.field80 : 𝓞 F) ^ r * R.nb * R.field82 * R.a₂

def powMulPowMulDef : 𝓞 F := R.ξ ^ r * (R.field77 : 𝓞 F) ^ r * R.field57 * R.field82 * R.b₂

def powMulPow3 : 𝓞 F := (R.field77 : 𝓞 F) ^ r * (R.field80 : 𝓞 F) ^ r * R.field57 * R.nb * R.c₂

def addMulDefMulDefEq : 𝓞 F := (R.s₀ + R.t₀) * R.powMulPow4

def mulDefEq : 𝓞 F := R.t₀ * R.powMulPowMulDef

def prodPowSub : 𝓞 F :=
  (∏ j, R.finPowAdd j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.finPowAddOneImp j ^ (ex r j - 1))

private theorem powMul_eq_field_pow :
    (R.powMulPow2 : 𝓞 F) = (R.field77 : 𝓞 F) ^ r * (R.field80 : 𝓞 F) ^ r * R.field57 * R.nb * R.field82 := by
  push_cast [powMulPow2]; ring

private theorem pow_mul_prodPow_mul_powMul_eq_powMul :
    R.α ^ r * (R.prodPowDefProdPowEq * R.powMulPow4) = R.powMulPow2 * R.a := by
  have hz : R.ζ ^ r * R.α ^ r = (R.field77 : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  have fieldMulEqProdFinPow : (R.field57 : 𝓞 F) * R.a = R.prodPowDefProdPowEq * R.a₂ := R.fieldMulEqProdFinPow
  rw [powMul_eq_field_pow, powMulPow4]
  linear_combination (R.prodPowDefProdPowEq * (R.field80 : 𝓞 F) ^ r * R.nb * R.field82 * R.a₂) * hz -
    ((R.field77 : 𝓞 F) ^ r * (R.field80 : 𝓞 F) ^ r * R.nb * R.field82) * fieldMulEqProdFinPow

private theorem pow_mul_prodPow_mul :
    R.β ^ r * (R.prodPowDef * R.powMulPowMulDef) = R.powMulPow2 * (R.c - R.a) := by
  have hx : R.ξ ^ r * R.β ^ r = (R.field80 : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  have mulSubEq : (R.nb : 𝓞 F) * (R.c - R.a) = R.prodPowDef * R.b₂ := R.mulSubEq
  rw [powMul_eq_field_pow, powMulPowMulDef]
  linear_combination (R.prodPowDef * (R.field77 : 𝓞 F) ^ r * R.field57 * R.field82 * R.b₂) * hx -
    ((R.field77 : 𝓞 F) ^ r * (R.field80 : 𝓞 F) ^ r * R.field57 * R.field82) * mulSubEq

private theorem prodPow_mul_powMul_eq : R.prodPowDefEqPow * R.powMulPow3 = R.powMulPow2 * R.c := by
  have fieldMulEq : (R.field82 : 𝓞 F) * R.c = R.prodPowDefEqPow * R.c₂ := R.fieldMulEq
  rw [powMul_eq_field_pow, powMulPow3]
  linear_combination -((R.field77 : 𝓞 F) ^ r * (R.field80 : 𝓞 F) ^ r * R.field57 * R.nb) * fieldMulEq

end FinPowAdd

def absInlEqGtRescaleBy {F : Type} [Field F] [NumberField F] {r : ℕ} (R : FinPowAdd F r) : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → 𝓞
    F
  | Sum.inl i => ![R.α, R.β, (R.rescaleBy : 𝓞 F) * R.prodPowDefProdPowEq * R.powMulPow4,
      (R.rescaleBy : 𝓞 F) * R.prodPowDef * R.powMulPowMulDef, (R.rescaleBy : 𝓞 F) * R.powMulPow2 * R.a,
      (R.rescaleBy : 𝓞 F) * R.powMulPow2 * (R.c - R.a), (R.rescaleBy : 𝓞 F) * R.powMulPow2 * R.c,
      (R.rescaleBy : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.prodPowSub] i
  | Sum.inr (Sum.inl i) => ![R.mulDefEq * R.powMulPow3, R.addMulDefMulDefEq * R.powMulPow3,
      R.mulDefEq * R.powMulPow4 - R.addMulDefMulDefEq * R.powMulPowMulDef] i
  | Sum.inr (Sum.inr vj) => ![R.finPowAdd, R.ub, R.finPowAddOneImp] vj.1 vj.2

theorem aeval_absInl_rel_eq {F : Type} [Field F] [NumberField F] {r : ℕ} (R : FinPowAdd F r)
    (i : Fin 7) : MvPolynomial.aeval (absInlEqGtRescaleBy R) (Arithmetic2.NSFactPrimeField.rel r i) = 0 := by
  have hμ : (R.rescaleBy : 𝓞 F) = R.M₀ * R.powMulPow2 := by push_cast [FinPowAdd.rescaleBy]; rfl
  have hA := R.pow_mul_prodPow_mul_powMul_eq_powMul
  have hB := R.pow_mul_prodPow_mul
  have hC := R.prodPow_mul_powMul_eq
  have hM : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.mulAddMul9
  fin_cases i <;>
    simp [Arithmetic2.NSFactPrimeField.rel, Arithmetic2.NSFactPrimeField.powerOf, Arithmetic2.NSFactPrimeField.mul2, absInlEqGtRescaleBy, FinPowAdd.prodPowSub,
        Fin.prod_univ_three,
      FinPowAdd.addMulDefMulDefEq, FinPowAdd.mulDefEq, ← FinPowAdd.prodPowDefProdPowEq.eq_1,
      ← FinPowAdd.prodPowDef.eq_1, ← FinPowAdd.prodPowDefEqPow.eq_1]
  · linear_combination (R.prodPowDefProdPowEq * R.powMulPow4) * hμ - (R.prodPowDefProdPowEq * R.powMulPow4 * R.powMulPow2) * hM -
      (R.prodPowDefProdPowEq * ((R.s₀ + R.t₀) * R.powMulPow4)) * hC +
      (R.prodPowDefProdPowEq * ((R.s₀ + R.t₀) * R.powMulPow4) - R.prodPowDefProdPowEq * R.t₀ * R.powMulPow4) * hB
  · linear_combination (R.prodPowDef * R.powMulPowMulDef) * hμ - (R.prodPowDef * R.powMulPowMulDef * R.powMulPow2) * hM -
      (R.prodPowDef * R.t₀ * R.powMulPowMulDef) * hC +
      (R.prodPowDef * R.t₀ * R.powMulPowMulDef - R.prodPowDef * (R.s₀ + R.t₀) * R.powMulPowMulDef) * hA
  · linear_combination -(R.rescaleBy : 𝓞 F) * hA
  · linear_combination -(R.rescaleBy : 𝓞 F) * hB
  · ring
  · linear_combination (R.rescaleBy : 𝓞 F) * hμ - (R.rescaleBy * R.powMulPow2 : 𝓞 F) * hM

def LogAbsLe {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ)
    (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
      Arithmetic2.NSFactPrimeField.logMaxOne (∏ j, u j ^ k j) ≤ Arithmetic2.NSFactPrimeField.logMaxOne y + (r : ℝ) ^ 4 * Arithmetic2.NSFactPrimeField.oneAddLog4 F) ∧
    (1 - 2 / (r : ℝ)) * logNorm y - fn36 (Ideal.span {y}) ≤
      logNorm (∏ j, u j ^ (ex r j - 1))

def LogAbsLeFinrankMul {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) :
    Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧ Arithmetic2.NSFactPrimeField.logMaxOne (y * ζ ^ r) ≤ logNorm y /
      finrank ℚ F + r * Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧
    Arithmetic2.NSFactPrimeField.logMaxOne α ≤ Arithmetic2.NSFactPrimeField.logMaxOne y / r + finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F

structure FinPowAdd.Struct64 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : FinPowAdd F r)
    (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  field31 : Arithmetic2.NSFactPrimeField.logMaxOne R.c ≤ AbcStatement2.ht X + Arithmetic2.NSFactPrimeField.oneAddLog4 F
  logMaxLeAdd : Arithmetic2.NSFactPrimeField.logMaxOne R.a ≤ AbcStatement2.ht X + Arithmetic2.NSFactPrimeField.oneAddLog4 F + (3 * finrank ℚ F + 1)
  field171 : Arithmetic2.NSFactPrimeField.logMaxOne (R.c - R.a) ≤ AbcStatement2.ht X + Arithmetic2.NSFactPrimeField.oneAddLog4 F + (3 * finrank ℚ F + 1) + 1
  field82 : finrank ℚ F * (AbcStatement2.ht X - (3 * finrank ℚ F + 1)) ≤ logNorm R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F
  field23 : fn36 (Ideal.span {R.a}) + fn36 (Ideal.span {R.c - R.a}) +
          fn36 (Ideal.span {R.c}) ≤ finrank ℚ F * AbcStatement2.logarithmicRadical X + 3 * (finrank ℚ F *
              Arithmetic2.NSFactPrimeField.oneAddLog4 F)
  field77 : LogAbsLe r R.finPowAdd R.field57 R.a
  field80 : LogAbsLe r R.ub R.nb (R.c - R.a)
  sc : LogAbsLe r R.finPowAddOneImp R.field82 R.c
  logAbsField : LogAbsLeFinrankMul r R.ζ R.α R.field77 R.a
  logAbsFieldSub : LogAbsLeFinrankMul r R.ξ R.β R.field80 (R.c - R.a)
  logAbsLe : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) +
          mul4 (finrank ℚ F) * Arithmetic2.NSFactPrimeField.oneAddLog4 F
  logMaxLeFinrank : Arithmetic2.NSFactPrimeField.logMaxOne R.s₀ ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.logMaxOne R.c + mul4 (finrank ℚ F) * Arithmetic2.NSFactPrimeField.oneAddLog4
          F

end ExplicitBounds2.NSZeroLeOne
