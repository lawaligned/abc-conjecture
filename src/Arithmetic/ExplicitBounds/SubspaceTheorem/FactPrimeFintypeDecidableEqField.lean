import Arithmetic.Criterion
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

def nullEqFinEqFin (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (d m k : ℕ)
    (r : WittPt p (κ × Fin d) (Alg K fun _ : ι × Fin d => m + 1)) (field20 : ℕ → ι) (τ : ι → ℝ) (γ : ℕ →
        ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (Alg K fun _ : ι × Fin d => m + 1) :=
  null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p K (m + 1) k r (fun x => τ x.1) γ
    (fun j _ => (∏ i, inclOf p _ K (X (field20 j, i))) ^ g j)

def absZeroEq (d κ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * κ
  | j + 2 => absZeroEq d κ G (j + 1) + κ + (d - 1) * G (j + 2)

def FactPrimeFintypeDecidableEqField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (d m k field13 arg48 kY : ℕ)
    (r : WittPt p (κ × Fin d) (Alg (ModP.Fbar p) fun _ : ι × Fin d => m + 1)) (field20 : ℕ → ι) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (g G : ℕ → ℕ) (a cc s₀ t₀ : ι) (M₀ : ℤ) (Y : Alg (ModP.Fbar p) fun _ : ι × Fin d
        => m + 1)
    (r3 : ℝ) (h : Fin d → MvPolynomial (Fin 2) (ModP.Fbar p)) (δ : Fin d → ℕ),
    1 ≤ d → a ≠ cc → ¬ (p : ℤ) ∣ M₀ → (∀ x, 0 ≤ τ x) →
    (∀ j, 1 ≤ j → j ≤ d → field20 j = cc ∧ g j = G (j + 1) ∧
      r3 + max (τ a) (τ cc) * absZeroEq d arg48 G (j + 1) ≤ γ j) →
    kY + 4 * (absZeroEq d arg48 G (d + 1) + G (d + 1) + arg48 + 2) ≤ field13 → 2 * field13 ≤ k →
    (∀ i, inclOf p _ (ModP.Fbar p) (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C (M₀ :
        ModP.Fbar p)) ∈
      relSpan p (ModP.Fbar p) (m + 1) k r) →
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ arg48) →
    Y ∈ wtLE p (fun _ : ι × Fin d => m + 1) (ModP.Fbar p) 1 kY →
    Y ∈ wtLE p (fun _ : ι × Fin d => m + 1) (ModP.Fbar p) (fun x => τ x.1) r3 →
    Y * inclOf p _ (ModP.Fbar p) (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (nullEqFinEqFin p (ModP.Fbar p) d m k r field20 τ γ g 1 ⊔ relSpan p (ModP.Fbar p) (m + 1) k r) *
        wtLE p (fun _ : ι × Fin d => m + 1) (ModP.Fbar p) 1 field13 →
    ∃ e : Fin d → ℕ, Y * inclOf p _ (ModP.Fbar p) (∏ i, X (cc, i) ^ e i) ∈
      nullEqFinEqFin p (ModP.Fbar p) d m k r field20 τ γ g (d + 1)

end ExplicitBounds2.SubspaceTheorem2
