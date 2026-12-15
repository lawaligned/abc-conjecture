module

public import Arithmetic.CoreLib.NSAbsFinEq.ConeActMulAction
public import Arithmetic.CoreLib.ModP.CombFintypeImp
public import Arithmetic.CoreLib.ModP.FrobLimitMapPtEmbEqGtSmulPtEmb

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq
open MetricCone

section Sec67
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ}
open Classical in
def existsData2Eq [Infinite K] (hM : M.totalOf = 1) (N : Fin k → OnePoint K) (z : Fin k → M.F) (s : K × K) : M.F :=
  if h : ∃ D : ProjLine.Data2 M k, (∀ v, D.g v = ProjLine.ptMatrix (N v)) ∧ D.z = z then (h.choose.h hM).eq20 s else 0
open Classical in
def frobLimitImageExtend [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Fin k → OnePoint K) (z : Fin k → M.F)
    (s : OnePoint K) : M.F :=
  ModP.frobLimit p (Finset.univ.image N) (Function.extend N z 0) s
def zeroOnePointOneOnePoint (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
def fn186 (ρ : ℕ) (x : M.F) : M.F := (x.aux26 1 0 one_pos).aux11 ρ
def fn225 (W : FieldSystem K) (l : ℝ≥0) {Γ : Type} (Z : Omega → Γ) : W.M.F := l • W.F (VarPath.F (Setoid.ker Z))
end Sec67

variable {p : ℕ} [Fact p.Prime] [NeZero p]
def algebraMapZModAlgebraicClosure (s : ZMod p) : OnePoint (AlgebraicClosure (ZMod p)) := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s :)
def zModDefStruct {n : ℕ} (x : ZMod (p ^ n)) : ZMod p := (x.val : ZMod p)

def Struct71 (W : ModP.ModPSystem p) (n : ℕ) : Type 1 :=
  ∀ {σ : Type} [Fintype σ], (σ → Omega → ZMod (p ^ n)) → (σ × Fin n → ℝ≥0) → W.M.F

structure AddFintypeDecidableEq {W : ModP.ModPSystem p} {n : ℕ} (ζ : Struct71 W n) (κ κ₁ : ℝ) (l : ℝ≥0) : Prop where
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a b,
    IsUniform (fun ω α => E α ω) → ζ E (a + b) = ζ E a ⊞₂ ζ E b
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) (t : ℝ≥0) a,
    IsUniform (fun ω α => E α ω) → ζ E (t • a) = t • ζ E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a b, IsUniform (fun ω α => E α ω) →
    MetricCone.inner_ (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x : ℝ) * eqMin σ n κ x y * b y
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → Omega → ZMod (p ^ n)) (i : τ ↪ σ) a,
    IsUniform (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)
  field157 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a (g : RenamingGroup),
    IsUniform (fun ω α => E α ω) → g • ζ E a = ζ (fun α => permute g (E α)) a
  eq_gt : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a (α γ : σ) (β χ : ZMod (p ^ n)),
    α ≠ γ → IsUnit β → IsUniform (fun ω α => E α ω) → (∀ m, fn162 (fun j => a (α, j)) m ≤ fn162 (fun j => a (γ, j)) m) →
    ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a = ζ E a
  omegaImpZModPowOmega : ∀ {Δ : Type} (E : Omega → ZMod (p ^ n)) (Z : Omega → Δ) (f : Δ → ZMod (p ^ n)) a, IsUniform E → Indep E Z →
    ∑ j, a ((), j) ≤ 1 →
    ζ (fun _ : Unit => fun ω => E ω + f (Z ω)) a ⊞₂ fn225 W l Z = ζ (fun _ : Unit => E) a ⊞₂ fn225 W l Z
  mod : ∀ (E E' : Omega → ZMod (p ^ n)) a, IsUniform E → IsUniform E' →
    dist (ζ (fun _ : Unit => E) a) (ζ (fun _ : Unit => E') a) ≤
      4 * (l * ∑ j, a ((), j)) * √(ModP.H fun ω => E ω - E' ω)
  omegaImpZMod : ∀ {Δ : Type} (E : Omega → ZMod (p ^ n)) (Z : Omega → Δ) a, IsUniform E → Indep E Z →
    MetricCone.inner_ (ζ (fun _ : Unit => E) a) (fn225 W 1 fun ω => (E ω, Z ω)) = totalOf n κ₁ fun j => a ((), j)
  fintypeDecidableEqImpOmegaImp2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a,
    IsUniform (fun ω α => E α ω) → ModP.StepMemExists W (ζ E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) (Z : Omega → Δ) a b
    (y y' : W.M.F), IsUniform (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → ModP.AndDependsOnRVStructure W Z y → ModP.AndDependsOnRVStructure W Z y' →
    dist (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') ^ 2 = dist (ζ E a) (ζ E b) ^ 2 + dist y y' ^ 2
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a,
    IsUniform (fun ω α => E α ω) → (ζ E a).average = 0
  tail : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a (A : ℝ≥0),
    IsUniform (fun ω α => E α ω) → (A * dist (ζ E a) ((ζ E a).aux11 A)) ^ 2 ≤ 3 * MetricCone.nrm (ζ E a) ^ 4

def Pred40 {W : ModP.ModPSystem p} {n : ℕ} (ζ : Struct71 W n) (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ) (e : ℝ) : Prop :=
  ∀ (E : σ → Omega → ZMod (p ^ n)) (N : Fin k → ZMod (p ^ n)) (β χ : ZMod (p ^ n)) (s : ZMod p),
    IsUniform (fun ω α => E α ω) → Function.Injective (fun v => zModDefStruct (N v)) → IsUnit β → s * zModDefStruct β = zModDefStruct χ →
    k * MetricCone.nrm (ζ E a) ^ 2 - (totalOf n κ (fun j => a (α, j)) - totalOf n κ fun j => a (γ, j)) - e ≤
      MetricCone.inner_ (frobLimitImageExtend p (fun v => algebraMapZModAlgebraicClosure (zModDefStruct (N v)))
          (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (algebraMapZModAlgebraicClosure s))
        (ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a)

def eq21 {W : ModP.ModPSystem p} {n η Λ} (𝒥 : ModP.CombFintypeImp W n η Λ) : Struct71 W n :=
  fun E a => 𝒥.comb E fun q => a (q.1, q.2.2) * (ModP.lo η q.2.1).toNNReal

end CoreLib.NSAbsFinEq
