module

public import Arithmetic.CoreLib.ModP.Lemmas14
public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports
public import Arithmetic.CoreLib.ModP.ImpGeZeroImpOmega

@[expose] public section

open Filter Topology MeasureTheory Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

section CombFintypeImp
variable {p : ℕ} [Fact p.Prime] [NeZero p] (W : ModPSystem p)
def AndDependsOnRVStructure {Γ : Type} (Z : Omega → Γ) (y : W.M.F) : Prop := StepMemExists W y ∧ DependsOnRV Z y
structure CombFintypeImp (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ], (σ → Omega → ZMod (p ^ n)) → (σ × Λ × Fin n → ℝ≥0) → W.M.F
  add_eq_add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a b,
    IsUniform (fun ω α => E α ω) → comb E (a + b) = comb E a ⊞₂ comb E b
  smulEq2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) (t : ℝ≥0) a,
    IsUniform (fun ω α => E α ω) → comb E (t • a) = t • comb E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a b, IsUniform (fun ω α => E α ω) →
    inner_ (comb E a) (comb E b) = ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * logRatio η
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → Omega → ZMod (p ^ n)) (i : τ ↪ σ) a,
    IsUniform (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → comb E a = comb (E ∘ i) fun q => a (i q.1, q.2)
  field157 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a (g : Ren),
    IsUniform (fun ω α => E α ω) → g • comb E a = comb (fun α => E α ∘ g.1.symm) a
  fintypeDecidableEqImpOmegaImp : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E E' : σ → Omega → ZMod (p ^ n)) a,
    IsUniform (fun ω α => E α ω) → IsUniform (fun ω α => E' α ω) →
    (∀ α l (j : Fin n), a (α, l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E α ω - E' α ω) →
    comb E a = comb E' a
  eq_gt : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a (α γ : σ) (β : (ZMod (p ^ n))ˣ)
    (χ : ZMod (p ^ n)) (i : Fin 2), α ≠ γ → IsUniform (fun ω α => E α ω) →
    (∀ l (m : ℕ), ∑ j : Fin n, (if m + i ≤ (j : ℕ) then a (α, l, j) else 0) ≤
      ∑ j : Fin n, if m ≤ (j : ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = comb E a
  omegaImpZModPowOmega : ∀ {Δ : Type} (E : Omega → ZMod (p ^ n)) (Z : Omega → Δ) (κ : Δ → ZMod (p ^ n)) a (ϱ : ℝ≥0),
    IsUniform E → Indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    comb (fun _ : Unit => fun ω => E ω + κ (Z ω)) a ⊞₂ ϱ • ofRV W Z = comb (fun _ : Unit => E) a ⊞₂ ϱ • ofRV W Z
  mass : ∀ (E : Omega → ZMod (p ^ n)) a, IsUniform E →
    inner_ (comb (fun _ : Unit => E) a) (ofRV W E) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * logRatio η
  omegaImpZMod2 : ∀ {Δ : Type} (E : Omega → ZMod (p ^ n)) (Z : Omega → Δ) a, IsUniform E → Indep E Z →
    inner_ (comb (fun _ : Unit => E) a) (ofRV W fun ω => (E ω, Z ω)) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * logRatio η
  fintypeDecidableEqImpOmegaImp2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a,
    IsUniform (fun ω α => E α ω) → StepMemExists W (comb E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) (Z : Omega → Δ) a b
    (y y' : W.M.F), IsUniform (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → AndDependsOnRVStructure W Z y → AndDependsOnRVStructure W Z y' →
    dist (comb E a ⊞₂ y) (comb E b ⊞₂ y') ^ 2 = dist (comb E a) (comb E b) ^ 2 + dist y y' ^ 2
  pos : ∀ {Δ : Type} (E : Omega → ZMod (p ^ n)) (Z : Omega → Δ) a (y : W.M.F), IsUniform E → Loc Z → AndDependsOnRVStructure W Z y →
    0 ≤ inner_ (comb (fun _ : Unit => E) a) y
  moment : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a (k : ℕ),
    IsUniform (fun ω α => E α ω) → Integrable (fun t : ℝ => t ^ (2 * k)) (comb E a).lawOn ∧
      ∫ t, t ^ (2 * k) ∂(comb E a).lawOn ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * nrm (comb E a) ^ (2 * k)
  omegaImpZModPowGe : ∀ (E E' : Omega → ZMod (p ^ n)) a (ϱ : ℝ≥0), IsUniform E → IsUniform E' → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    dist (comb (fun _ : Unit => E) a) (comb (fun _ : Unit => E') a) ≤ 4 * ϱ * √(H fun ω => E ω - E' ω)
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a,
    IsUniform (fun ω α => E α ω) → (comb E a).average = 0
  unit : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod (p ^ n)) a (β : σ → (ZMod (p ^ n))ˣ),
    IsUniform (fun ω α => E α ω) → comb (fun α ω => β α * E α ω) a = comb E a

variable {W}
open Classical in
def CombFintypeImp.fn257 {n η Λ} (𝒥 : CombFintypeImp W n η Λ) (l : Λ) (j : Fin n) (E₁ E₂ : Omega → ZMod (p ^ n)) (s : OnePoint (ZMod p)) :
    W.M.F :=
  𝒥.comb (match s with
      | OnePoint.infty => ![E₂, E₁]
      | (s : ZMod p) => ![fun ω => E₁ ω + s.val * E₂ ω, E₂])
    fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0
open Classical in
def CombFintypeImp.FinOmegaImp {n η Λ} (𝒥 : CombFintypeImp W n η Λ) : Prop :=
  ∀ (l : Λ) (j : Fin n) (E₁ E₂ : Omega → ZMod (p ^ n)) (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)),
    IsUniform (fun ω => (E₁ ω, E₂ ω)) → 3 ≤ N.card →
    let h := frobLimit p (N.map (ptEmb p))
      (fun v => (lo η l).toNNReal • 𝒥.fn257 l j E₁ E₂ (Function.invFun (ptEmb p) v)) (ptEmb p s)
    nrm h ^ 2 = N.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * logRatio η - 2 * N.card * lo η l * (upperEnd η l - lo η l) +
      (upperEnd η l ^ 2 - lo η l ^ 2) ∧
    dist h (((N.card : ℝ≥0) * (lo η l).toNNReal) • 𝒥.fn257 l j E₁ E₂ s) ^ 2 = upperEnd η l ^ 2 - lo η l ^ 2
end CombFintypeImp

end CoreLib.ModP
