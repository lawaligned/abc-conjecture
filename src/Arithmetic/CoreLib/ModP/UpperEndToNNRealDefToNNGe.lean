module

public import Arithmetic.CoreLib.ModP.CombFintypeImp
public import Arithmetic.CoreLib.ModP.AuxEqCondProjSmul
public import Arithmetic.CoreLib.ModP.ToInt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

section Sec110
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
open Classical in
def eqGt5 {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  frobLimit p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0) ((s : K) : OnePoint K)
end Sec110

def zeroDefGe : Fin 3 → ℕ := ![0, 2, 3]
def mulSubDiv (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def upperEndToNNRealDefToNNGe (η l : ℝ) : ℝ≥0 := (upperEnd η l).toNNReal
def toNNRealDefAddMul (η l : ℝ) : ℝ≥0 := (lo η l).toNNReal
def addMul {m : ℕ} (E₁ E₂ : Omega → ZMod m) (s : ℤ) : Omega → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω
def field6 {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

variable {p : ℕ} [Fact p.Prime] [NeZero p]
structure TowerConstants2 (W : ModPSystem p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (Omega → ZMod (p ^ n)) → W.M.F
  q : ℕ → (Omega → ZMod (p ^ n)) → W.M.F
  f : ℕ → (Omega → ZMod (p ^ n)) → W.M.F
  zeroEqZero : ∀ E, IsUniform E → G 0 E = 0
  eqvIs3 : ∀ j ≤ n, EqvIsUniformImp (G j)
  le15 : ∀ j ≤ n, Le (G j) (G j)
  leIsUniformImp : ∀ j ≤ n, ∀ E, IsUniform E → G j (fun ω => -E ω) = G j E
  le26 : ∀ j ≤ n, ∀ E E', IsUniform E → IsUniform E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  field126 : ∀ j ≤ n, Le (G j) (ofRV W)
  leIsUniformImpNrmPow : ∀ j ≤ n, ∀ E, IsUniform E → nrm (G j E) ^ 2 = j * logRatio η ∧ Pred42 (G j E)
  field142 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, EqvIsUniformImp fun E => field6 α (G j E) (G (j + 1) E)
  ltMemIcc : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, Le (fun E => field6 α (G j E) (G (j + 1) E)) (ofRV W)
  one15 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, IsUniform E → Pred42 (field6 α (G j E) (G (j + 1) E)) ∧
    nrm (field6 α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * logRatio η ∧
    dist (field6 α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * logRatio η
  ltEqvIs : ∀ j < n, EqvIsUniformImp (q j)
  field141 : ∀ j < n, Le (q j) fun E => upperEndToNNRealDefToNNGe η lam • ofRV W E
  ltIsUniformImpNrmLe : ∀ j < n, ∀ E, IsUniform E → nrm (q j E) ≤ 2 * lam * √(n + 1)
  eqvIs : ∀ j < n, EqvIsUniformImp (f j)
  ltOfRV : ∀ j < n, Le (f j) (ofRV W)
  ltIsUniformImpNrmPow : ∀ j < n, ∀ E, IsUniform E → nrm (f j E) ^ 2 = Real.log p + j * logRatio η
  ltIsUniformPairedImpPred : ∀ j < n, ∀ E₁ E₂, IsUniform (paired E₁ E₂) → Pred42 (q j E₁ ⊞₂ upperEndToNNRealDefToNNGe η lam • G j E₂)
  ltIsUniformPaired : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), IsUniform (paired E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (addMul E₁ E₂ s) ⊞₂ upperEndToNNRealDefToNNGe η lam • G j E₂ = q j (addMul E₁ E₂ s') ⊞₂ upperEndToNNRealDefToNNGe η lam • G j E₂
  field163 : ∀ j < n, ∀ (r : (Omega → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) → ∀ E₁ E₂, IsUniform (paired E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (addMul E₁ E₂ (zeroDefGe v)) ⊞₂ lam.toNNReal • G j E₂
    let u := eqGt5 p (fun v => (zeroDefGe v : ℤ)) x 6
    InPolar u ∧ zero3 W (mulSubDiv η lam) u = q j (addMul E₁ E₂ 6) ⊞₂ upperEndToNNRealDefToNNGe η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : Omega → Δ) (y : Fin 3 → W.M.F), Indep (paired E₁ E₂) Z → (∀ v, DependsOnRV Z (y v)) →
      eqGt5 p (fun v => (zeroDefGe v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ eqGt5 p (fun v => (zeroDefGe v : ℤ)) y 6
  ltGeZeroOneLe : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, IsUniform E → InPolar (aux28 W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (aux28 W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤ lam ^ 2 / ρ
  ltGeZero : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', IsUniform (paired E E') →
    condProj E (lam.toNNReal • ofRV W (addMul E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  field107 : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (logRatio η) / k ≤ α → α ≤ 1 → IsUniform (paired E₁ E₂) →
    let x := fun v : Fin k => toNNRealDefAddMul η lam • (field6 α (G j (addMul E₁ E₂ (c v))) (G (j + 1) (addMul E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * nrm (x v)) ^ 2 - nrm (eqGt5 p c x s) ^ 2 ≤ 2 * k * lo η lam * (upperEnd η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * toNNRealDefAddMul η lam)⁻¹ • eqGt5 p c x s)
      (field6 (α - 1 / k) (G j (addMul E₁ E₂ s)) (G (j + 1) (addMul E₁ E₂ s)) ⊞₂ field6 (1 / k) (G j E₂) (G (j + 1) E₂)) ≤
        η * √(2 * logRatio η) / k
  field109 : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → IsUniform (paired E₁ E₂) →
    dist (eqGt5 p c (fun v => q j (addMul E₁ E₂ (c v)) ⊞₂ upperEndToNNRealDefToNNGe η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (addMul E₁ E₂ s) ⊞₂ upperEndToNNRealDefToNNGe η lam • G j E₂)) ≤ 7 * lam * √(logRatio η)

def TowerConstants2.addOne2 {W : ModPSystem p} {n : ℕ} {lam η : ℝ} (T : TowerConstants2 W n lam η) (j : ℕ) (α : ℝ) (E : Omega → ZMod (p ^ n)) :
    W.M.F := field6 α (T.G j E) (T.G (j + 1) E)

structure Struct63 (field54 : ModPSystem p) (n : ℕ) (lam η : ℝ) where
  W : ModPSystem p
  [dense : W.IsDense]
  φ : W.M.toLatticeSystem.Hom field54.M.toLatticeSystem
  dimOf : ∀ S : W.M.Sub Unit, FinSystem.dimOf (M := field54.M) (φ.app Unit S) = FinSystem.dimOf S
  smulEqSmul3 : ∀ (g : Ren) (y : W.M.F), FinSystem.fn101 φ dimOf (g • y) = g • FinSystem.fn101 φ dimOf y
  varPathCoordIdxIsTame : ∀ x : VarPath CoordIdx, x.IsTame → FinSystem.fn101 φ dimOf (W.F x) = field54.F x
  T : TowerConstants2 W n lam η
attribute [instance] Struct63.dense
def Struct63.fn271 {field54 : ModPSystem p} {n : ℕ} {lam η : ℝ} (S : Struct63 field54 n lam η) (y : S.W.M.F) : field54.M.F := FinSystem.fn101 S.φ S.dimOf y

end CoreLib.ModP
