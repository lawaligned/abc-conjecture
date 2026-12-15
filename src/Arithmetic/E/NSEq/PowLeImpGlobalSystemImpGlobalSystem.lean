import Arithmetic.E.NSEq.AddFintypeInvPowFieldInvPow
import Arithmetic.ExplicitBounds.GlobalSystemDegreeFnScaleStruct
import Arithmetic.ExplicitBounds.FinsetPrimesMem.FinsetPrimesMem
import Arithmetic.ExplicitBounds.PowLeImpPowLeTheoremIccPow

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSEq14
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone

structure Struct35 {A : GlobalSystem} (d : DegreeFn A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : d.Struct65 c₀
  logLe : ExplicitBounds2.LogLeAnd n b C c₀ J t
  ζ : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, Struct71 (p := P) (A.res P) n
  leMemField : LeMemZeroLt d b C J t (field24 (1 / 2) (invPow t) (t ^ b)) ζ
  field38 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    JetTheory.NSAddFintypeLam.AddFintypeLamStruct (invPow t) (field24 (1 / 2) (invPow t) (t ^ b)) (fn289 b t) (ζ' P) (ζ P)

def Struct35.Λ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : Struct35 d n) : Finset ℝ := field24 (1 / 2) (invPow W.t) (W.t ^ W.b)

def GlobalSystemDegreeFnStructFinPow : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : Struct35 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (fn136 : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.RangeStepFinite y ∧ ProjLine.IntegralIn y ⌊W.t ^ (W.b + 5)⌋₊) ∧ MeanAbsAverageAbsLe d W.c₀ W.b W.C W.J W.t (pow2 W.t W.Λ) W.ζ j z (ModP.toIntCoordOfMul z 0) y fn136 err

def GlobalSystemDegreeFnStructPowDiv : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : Struct35 d n),
  ((fn289 W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ pow2 W.t W.Λ ∧ pow2 W.t W.Λ ≤ JetTheory.sumMemUpperEndPowSub (invPow W.t) W.Λ ∧
  JetTheory.sumMemUpperEndPowSub (invPow W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * pow2 W.t W.Λ ∧
  JetTheory.sumMemUpperEndPowSub (invPow W.t) W.Λ ≤ 2 / 5 * ((fn289 W.b W.t : ℕ) : ℝ) ^ 2

namespace Struct35
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : Struct35 d n)
def powAddDef : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def divSqrtDef : ℝ := 3 / √W.t
def mulPowMulPowAdd : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def mulPowMulAddMul : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def sqrtMulDef : ℝ := √(2 * n) * invPow W.t * (fn289 W.b W.t : ℝ)
def mulPowAddMulAdd (k : ℕ) (s : ℝ) : ℝ := invPow W.t * (n * pow2 W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (fn289 W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end Struct35

def GlobalSystemDegreeFnStruct2 : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : Struct35 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.RangeStepFinite y ∧ ProjLine.IntegralIn y W.powAddDef ∧ d.D y ≤ (1 + W.divSqrtDef) * ((j : ℕ) + 1) * pow2 W.t W.Λ * z + W.mulPowMulPowAdd ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * fn268 W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ ExplicitBounds2.iccPowMul W.J, P ∉ B → ∃ E, ExplicitBounds2.IsUniformEqGt ((P : ℕ) ^ n) (fun _ : Unit => ModP.toIntCoordOfMul z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.pushforwardEqRes P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.mulPowMulAddMul
def GlobalSystemImpGlobalSystem : Prop := GlobalSystemDegreeFnStructFinPow → GlobalSystemDegreeFnStruct2

def GlobalSystemDegreeFnStructMemIccPow : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : Struct35 d n),
  (∀ P ∈ ExplicitBounds2.iccPowMul W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    field33 (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    Pred40 (W.ζ P) (pow2 W.t W.Λ) α γ a k (W.mulPowAddMulAdd k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.mulPowAddMulAdd k s ∧ W.mulPowAddMulAdd k s ≤ n * ((fn289 W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def FintypeDecidableImpGlobalSystemDef : Prop := ExplicitBounds2.FintypeDecidableEqNe → GlobalSystemDegreeFnStructMemIccPow

def GlobalSystemDegreeFnStruct3 : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : Struct35 d n), ∀ P ∈ ExplicitBounds2.iccPowMul W.J,
  AddFintypeDecidableEq (W.ζ P) (pow2 W.t W.Λ) (sumMemInvPowMulLogRatio W.t W.Λ) (fn289 W.b W.t) ∧
  JetTheory.Struct18 (W.ζ' P) (JetTheory.sumMemUpperEndPowSub (invPow W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    IsUniform (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.sqrtMulDef * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    IsUniform (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def GlobalSystemDegreeFnStructFinsetMem : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : Struct35 d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : ExplicitBounds2.FinsetPrimesMem d n, ExplicitBounds2.PowDivLe S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.field105 = W.c₀ ∧ S.eq32 = W.ζ ∧ S.field128 = W.ζ'

def PowLeImpGlobalSystemImpGlobalSystem : Prop := ExplicitBounds2.PowLeImp → GlobalSystemDegreeFnStruct2 → GlobalSystemDegreeFnStructMemIccPow → GlobalSystemDegreeFnStruct3 → GlobalSystemDegreeFnStructPowDiv → GlobalSystemDegreeFnStructFinsetMem

end Arithmetic2.E.NSEq14
