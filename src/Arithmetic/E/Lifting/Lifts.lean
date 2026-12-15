import Arithmetic.E.NSIsUniformP.MulPowMulToNNRealDef
import Arithmetic.E.NSIsUniformP.CombUnitEqGtEqGtEq
import Arithmetic.NSDef.FinsetMemPow
import Arithmetic.ExplicitBounds.MaxDefMulPow

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP MetricCone
open CoreLib.ModP.NSImpImp2 (fn144 fn225)
open Arithmetic2.NSDef (Def2 fn284 invPow invPowDefDef fn75)
open Arithmetic2.E.NSIsUniformP (ExistsImpGeZero)

def liftExp (n : ℕ) : ℕ := 84 * n + 94 + ExplicitBounds2.maxDefMulPow 2000 n

def Lifts : Prop := ∀ {A : GlobalSystem} (d : DegreeFn A), d.Struct65 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((ExplicitBounds2.maxDefMulPow 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (liftExp n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  NSDef.FinsetMemPow d (fun p _ _ _ 𝒥 => JetTheory.NonemptyImpMem (p := p) 𝒥) n 10 2 (liftExp n) (liftExp n * 530) J t

def fn122 (t : ℝ) : ℕ := ⌈t ^ 7⌉₊
def fn71 {k : ℕ} (v : Fin k) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 1 / 2
def fn20 (t : ℝ) : ℝ≥0 := 2 + fn122 t / 2
def mulUpperEndSub (η l : ℝ) : ℝ := lo η l * (upperEnd η l - lo η l)
def mulSqrtMulAddOne (η l : ℝ) (j : ℕ) : ℝ := lo η l * √((2 * j + 1) * logRatio η)
def mulUpperDivSub (t η l ν e r : ℝ) : ℝ := mulUpperEndSub η l / (ν - 1) + 4 * e + fn122 t * e ^ 2 / ν + r * (fn122 t + 2)
def invPowDiv (t : ℝ) : ℝ := t⁻¹ ^ 5 / √t

structure Holds (p n : ℕ) (t η l : ℝ) : Prop where
  par : ModP.Struct39 p η l
  width : η = t⁻¹ ^ 2
  le24 : 10 ^ 6 ≤ t
  order : (n : ℝ) ≤ t
  pow : t ^ 20 ≤ l

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p]

def NrmEqAnd (V : ModPSystem p) (t η l ν : ℝ) (q : ℤ → V.M.F) : Prop := ∀ σ, nrm (q σ) = ν ∧ (q σ).average = 0 ∧
  ∀ g, g = eqGt5 p (fun v : Fin ⌈l⌉₊ => ((v : ℕ) : ℤ) + 1) (fun v => q (((v : ℕ) : ℤ) + 1)) σ →
    (⌈l⌉₊ * ν) ^ 2 - 2 * ⌈l⌉₊ * mulUpperEndSub η l ≤ nrm g ^ 2 ∧ dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

def fn215 {W : ModPSystem p} {n : ℕ} {l η : ℝ} (T : TowerConstants2 W n l η) (j : ℕ) (E₁ E₂ : Omega → ZMod (p ^ n)) (σ : ℤ) : W.M.F :=
  fn225 T j 1 (addMul E₁ E₂ σ) E₂
end Prime

def FactPrimeNeZeroModPSystemDist : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ModPSystem p} (x y : V.M.F) (e c : ℝ), dist y x ≤ e →
  0 < c → c / 2 + e ≤ nrm x → nrm y / 2 - e ^ 2 / c ≤ nrm x - dist ((1 / 2 : ℝ≥0) • y) x

def FactPrimeNeZeroModPSystemImp : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ModPSystem p} {n : ℕ} {t η l ν : ℝ} {q : ℤ → V.M.F},
  Holds p n t η l → 2 ≤ ν → NrmEqAnd V t η l ν q → ∃ (γ : ℤ → V.M.F) (μ : ℝ), ∀ σ, nrm (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3 / t ∧ ∀ a : Fin (fn122 t + 2) → V.M.F, (∀ v, (a v).average = 0) →
      μ * (∑ v, (μ - dist (a v) (γ (fn144 _ v))) - mulUpperEndSub η l / (ν - 1)) ≤ inner_ (eqGt5 p (fn144 _) a σ) (γ σ)

def FactPrimeNeZero16 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ModPSystem p} {n : ℕ} {t η l ν r e r₀ : ℝ} {q : ℤ → V.M.F}
  (y a : Fin (fn122 t + 2) → V.M.F) (σ : ℤ), Holds p n t η l → 10 ≤ ν → NrmEqAnd V t η l ν q → e ≤ ν / 5 →
  (∀ v, nrm (y v) = r ∧ dist (y v) (q (fn144 _ v)) ≤ e - 1 ∧ (a v).average = 0 ∧ dist (a v) (fn71 v • y v) ≤ r₀) →
  ∑ v, nrm (a v) - nrm (eqGt5 p (fn144 _) a σ) ≤ mulUpperDivSub t η l ν e (2 * r₀)

def FactPrimeNeZeroModPSystemFin : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ModPSystem p} {k : ℕ} (z : Fin (k + 2) → V.M.F) (r : ℝ)
  (σ : ℤ), k + 2 ≤ p → (∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → nrm (z v) ≤ r) → dist (eqGt5 p (fn144 _) z σ) (z 0 ⊞₂ z 1) ≤ k * r

def FactPrimeNeZero31 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {field54 : ModPSystem p} {n j : ℕ} {t η l : ℝ} (S : Struct63 field54 n l η)
  {E₁ E₂ : Omega → ZMod (p ^ n)}, Holds p n t η l → j < n → IsUniform (paired E₁ E₂) →
  NrmEqAnd S.W t η l (mulSqrtMulAddOne η l j) (fn215 S.T j E₁ E₂) ∧
    NrmEqAnd field54 t η l (mulSqrtMulAddOne η l j) fun σ => S.fn271 (fn215 S.T j E₁ E₂ σ)

def FactPrimeNeZero28 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {field54 : ModPSystem p} {n j : ℕ} {η l : ℝ} (S : Struct63 field54 n l η),
  ModP.Struct39 p η l → ExistsImpGeZero S → j < n → Le (S.T.G j) (S.T.G (j + 1)) ∧
    (EqvIsUniformImp fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) ∧
    Le (fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E

def FactPrimeNeZero29 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {field54 : ModPSystem p} {n j : ℕ} {η l : ℝ} (S : Struct63 field54 n l η)
  {E₁ E₂ : Omega → ZMod (p ^ n)} (σ : ℤ), ModP.Struct39 p η l → ExistsImpGeZero S → j < n → IsUniform (paired E₁ E₂) →
  inner_ (fn215 S.T j E₁ E₂ σ) (fn215 S.T j E₁ E₂ 0 ⊞₂ fn215 S.T j E₁ E₂ (-1)) = 2 * mulSqrtMulAddOne η l j ^ 2 - lo η l ^ 2 * logRatio η ∧
    dist (fn215 S.T j E₁ E₂ 0 ⊞₂ fn215 S.T j E₁ E₂ (-1)) ((2 : ℝ≥0) • fn215 S.T j E₁ E₂ σ) ^ 2 = 2 * lo η l ^ 2 * logRatio η

def FactPrimeNeZero30 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {field54 : ModPSystem p} {n j : ℕ} {t η l : ℝ} (S : Struct63 field54 n l η)
  {E₁ E₂ : Omega → ZMod (p ^ n)} (σ : ℤ), Holds p n t η l → ExistsImpGeZero S → j < n → IsUniform (paired E₁ E₂) →
  dist ((fn20 t)⁻¹ • eqGt5 p (fn144 (fn122 t + 2)) (fun v => fn71 v • fn215 S.T j E₁ E₂ (fn144 _ v)) σ)
    (fn215 S.T j E₁ E₂ σ) ≤ 3 * lo η l * (invPowDiv t + t⁻¹ ^ 8)

def Pred47 : Prop := ∀ {p n j : ℕ} {t η l ε : ℝ}, Holds p n t η l → j < n → 0 ≤ ε → ε ≤ 2 * t⁻¹ ^ 5 →
  10 ≤ mulSqrtMulAddOne η l j ∧ lo η l * ε + 6 ≤ mulSqrtMulAddOne η l j / 5 ∧
    (mulSqrtMulAddOne η l j + lo η l * ε + 14) * mulUpperDivSub t η l (mulSqrtMulAddOne η l j) (lo η l * ε + 6) 9 ≤
      (1 + 3 / √t) * lo η l ^ 2 * logRatio η

structure OrderOneLe [K : Def2] (n : ℕ) (s : Sc) : Prop where
  order : 1 ≤ n
  exponent : 20 ≤ K.al
  ok : Def2.IsValid s

def DefPredOrderOne : Prop := ∀ [Def2] {n : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)] [NSDef.Pred12 ((10 : ℕ) : ℝ)], OrderOneLe n s →
  ∀ p : PrimeWindow 10 s.J, Holds p.1 n (fn284 s) (invPow s) s.lam

def DefGlobalSystemDegreeFn8 : Prop := ∀ [Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n j : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)]
  [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C] {𝒮 : Arithmetic2.NSDef.fn2 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : Arithmetic2.NSDef.ImpImp5 d 𝒮 j (fn122 (fn284 s) + 2) 1 ε₁ ε₂ D₁ D₂), d.Struct65 C → OrderOneLe n s → j < n →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (y z : Fin (fn122 (fn284 s) + 2) → A.M.F) (R : ℕ) (r : ℝ), (R : ℝ) ≤ s.lam ^ 2 ∧
    (∀ v, A.RangeStepFinite (z v) ∧ ProjLine.IntegralIn (z v) R ∧ |(z v).average| ≤ 2 ∧ nrm (y v) = r ∧ dist (z v) (fn71 v • y v) ≤ 2 ∧
      dist (z v).average2 (fn71 v • y v) ≤ 2) ∧
    ∑ v, d.D (z v) ≤ fn20 (fn284 s) * (lo (invPow s) s.lam * (D₁ + D₂ + s.lam ^ 5)) ∧
    AlmostAll (ε₁ + ε₂ + s.lamInvPow 1) fun p => ∀ v,
      dist (A.pushforwardEqRes p.1 (y v)) ((𝒮 p).fn271 (U.x p v)) ≤ lo (invPow s) s.lam * (ε₁ + ε₂) + 5

def DefGlobalSystemDegreeFn : Prop := ∀ [Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {s : Sc} [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C]
  {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) (hf : ∀ v, A.RangeStepFinite (z v)) (hz : ∀ v, ProjLine.IntegralIn (z v) R), d.Struct65 C →
  Def2.IsValid s → 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ 2 * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
  AlmostAll (2 * s.lamInvPow 1) fun p : PrimeWindow 10 s.J => ∀ x : Fin k → (A.res p.1).M.F,
    dist (A.pushforwardEqRes p.1 ((NSImpImp2.fn159 z R hf hz).eq20 (oneNamespaceGlobalSystem (Q, 1))))
      (eqGt5 (K := AlgebraicClosure (ZMod p.1)) p.1 (fn144 k) x Q) ≤ ∑ v, dist (A.pushforwardEqRes p.1 (z v)) (x v) + 1

def DefGlobalSystemDegreeFn7 : Prop := ∀ [Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n j Q : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)]
  [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C] {𝒮 : Arithmetic2.NSDef.fn2 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : Arithmetic2.NSDef.ImpImp5 d 𝒮 j (fn122 (fn284 s) + 2) 1 ε₁ ε₂ D₁ D₂), d.Struct65 C → OrderOneLe n s → j < n → 1 ≤ Q →
  Real.log Q ≤ 2 * s.J → ε₁ ≤ invPowDefDef s 5 → ε₂ ≤ invPowDefDef s 5 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ h,
    IsRat d h (s.lam ^ 4) (fn20 (fn284 s) * lo (invPow s) s.lam * (D₁ + D₂ + fn75 s * Real.log Q + s.lam ^ 21)) ∧
    AlmostAll (ε₁ + ε₂ + 3 * s.lamInvPow 1) fun p => dist (A.pushforwardEqRes p.1 h)
      ((𝒮 p).fn271 (eqGt5 p.1 (fn144 _) (fun v => fn71 v • U.x p v) Q)) ≤ fn20 (fn284 s) * (lo (invPow s) s.lam * (ε₁ + ε₂) + 14)

def DefGlobalSystemDegreeFnPredImpImp : Prop := ∀ [Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n j Q : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)]
  [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C] {𝒮 : Arithmetic2.NSDef.fn2 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : Arithmetic2.NSDef.ImpImp5 d 𝒮 j (fn122 (fn284 s) + 2) 1 ε₁ ε₂ D₁ D₂), d.Struct65 C → OrderOneLe n s →
  (∀ p, ExistsImpGeZero (𝒮 p)) → j < n → 1 ≤ Q → Real.log Q ≤ 2 * s.J → ε₁ ≤ invPowDefDef s 5 → ε₂ ≤ invPowDefDef s 5 → D₁ ≤ s.J ^ 2 / 2 →
  D₂ ≤ s.J ^ 2 / 2 → ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + fn75 s * Real.log Q + s.lam ^ 21) ∧
    AlmostAll (ε₁ + ε₂ + 3 * s.lamInvPow 1) fun p => dist (A.pushforwardEqRes p.1 w) ((𝒮 p).fn271
      ((𝒮 p).T.addOne2 j 1 (addMul (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p))) ≤ ε₁ + ε₂ + 7 / 2 * invPowDiv (fn284 s)

def DefGlobalSystemDegreeFnPredStruct : Prop := ∀ [Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n j : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)]
  [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C] (𝒮 : Arithmetic2.NSDef.fn2 A n 10 s) (z ε₁ ε₂ D₁ D₂ : ℝ), d.Struct65 C →
  OrderOneLe n s → (∀ p, ExistsImpGeZero (𝒮 p)) → j < n → 30 * s.logDefFilter n 10 ≤ z → z ≤ 2 * s.J → ε₁ ≤ invPowDefDef s 5 → ε₂ ≤ invPowDefDef s 5 →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
  Arithmetic2.NSDef.PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) (z / 2 + s.logDefFilter n 10) ε₁ D₁ →
  Arithmetic2.NSDef.PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expDivTheorem z)) ε₂ D₂ →
  Arithmetic2.NSDef.PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (ε₁ + ε₂ + 4 * invPowDiv (fn284 s))
    (D₁ + D₂ + fn75 s * Real.log (expDivTheorem z) + s.lam ^ 219)

def DefGlobalSystemDegreeFn4 : Prop := ∀ [K : Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)]
  [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C] (𝒮 : Arithmetic2.NSDef.fn2 A n 10 s), d.Struct65 C → NSIsUniformP.Pred6 n 6 s →
  (∀ p, ExistsImpGeZero (𝒮 p)) → ∀ j ≤ n, ∀ z : ℝ, s.logDefFilter n 10 ≤ z → z ≤ 30 * s.logDefFilter n 10 →
  Arithmetic2.NSDef.PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G j) z (2 * invPowDefDef s 6) (s.lam ^ 256)

def DefGlobalSystemDegreeFn2 : Prop := ∀ [K : Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n : ℕ} {s : Sc} [NSDef.Pred12 (n : ℝ)]
  [NSDef.Pred12 ((10 : ℕ) : ℝ)] [NSDef.Pred12 C] (𝒮 : Arithmetic2.NSDef.fn2 A n 10 s), d.Struct65 C → NSIsUniformP.Pred6 n 6 s →
  (∀ p, ExistsImpGeZero (𝒮 p)) → 5 * (2 * Real.log s.J + 4) ^ n ≤ √(fn284 s) → ∀ j ≤ n, ∀ z : ℝ, 10 * s.logDefFilter n 10 ≤ z →
  z ≤ 2 * s.J → Arithmetic2.NSDef.PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G j) z
    ((5 * (2 * Real.log s.J + 4) ^ j - 4) * invPowDiv (fn284 s))
    (fn75 s * j * z + (2 * (2 * Real.log s.J + 4) ^ j - 1) * s.lam ^ 256)

def FactPrimeImpFactPrime13 : Prop := FactPrimeNeZeroModPSystemImp → FactPrimeNeZeroModPSystemDist → FactPrimeNeZero16
def FactPrimeImpFactPrimeDefFactPrime : Prop := FactPrimeNeZero28 → FactPrimeNeZero29
def FactPrimeImpFactPrime17 : Prop := FactPrimeNeZeroModPSystemImp → FactPrimeNeZeroModPSystemDist → FactPrimeNeZeroModPSystemFin → FactPrimeNeZero31 → FactPrimeNeZero29 → FactPrimeNeZero30
def DefPredImpDefGlobalImpDefGlobal : Prop := DefPredOrderOne → DefGlobalSystemDegreeFn8 → DefGlobalSystemDegreeFn → FactPrimeNeZero31 → FactPrimeNeZero16 → Pred47 → DefGlobalSystemDegreeFn7
def DefPredImpDefGlobalImpFactPrime : Prop := DefPredOrderOne → DefGlobalSystemDegreeFn7 → FactPrimeNeZero30 → DefGlobalSystemDegreeFnPredImpImp
def DefGlobalImpDefGlobalDefEq : Prop := DefGlobalSystemDegreeFnPredImpImp → DefGlobalSystemDegreeFnPredStruct
def DefPredImpDefGlobal : Prop :=
  NSIsUniformP.DefPredImpPrimeWindowLeSum → NSIsUniformP.DefGlobalSystemDegreeFnPredImpGe → NSIsUniformP.DefGlobalSystemDegreeFn9 → NSIsUniformP.DefGlobalSystemDegreeFn6 → DefGlobalSystemDegreeFn4
def DefGlobalImpDefGlobal : Prop := DefGlobalSystemDegreeFn4 → DefGlobalSystemDegreeFnPredStruct → DefGlobalSystemDegreeFn2
def DefGlobalImpLifts : Prop := DefGlobalSystemDegreeFn2 → Lifts

theorem lifts2 (num : NSIsUniformP.DefPredImpPrimeWindowLeSum) (zero : NSIsUniformP.DefGlobalSystemDegreeFnPredImpGe) (succ : NSIsUniformP.DefGlobalSystemDegreeFn9)
    (small : NSIsUniformP.DefGlobalSystemDegreeFn6) (fn230 : FactPrimeNeZeroModPSystemDist) (test : FactPrimeNeZeroModPSystemImp) (two : FactPrimeNeZeroModPSystemFin) (lines : FactPrimeNeZero31)
    (cons : FactPrimeNeZero28) (p3 : Pred47) (le_mul_pow_mul_and : DefPredOrderOne) (fn127 : DefGlobalSystemDegreeFn8) (red : DefGlobalSystemDegreeFn)
    (sub5 : FactPrimeImpFactPrime13) (f3 : FactPrimeImpFactPrimeDefFactPrime) (f4 : FactPrimeImpFactPrime17) (aux46 : DefPredImpDefGlobalImpDefGlobal) (fibre : DefPredImpDefGlobalImpFactPrime)
    (eqEq7 : DefGlobalImpDefGlobalDefEq) (least : DefPredImpDefGlobal) (sizes : DefGlobalImpDefGlobal) (top : DefGlobalImpLifts) : Lifts :=
  top (sizes (least num zero succ small) (eqEq7 (fibre le_mul_pow_mul_and (aux46 le_mul_pow_mul_and fn127 red lines (sub5 test fn230) p3)
    (f4 test fn230 two lines (f3 cons)))))

end Arithmetic2.E.Lifting
