import Arithmetic.FintypeCardLe

section

noncomputable section
namespace Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField Arithmetic2

def FieldNumberFieldFinrankEqImp (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ logPlus (Algebra.norm ℤ (z (u j))) ≤ k * J ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (logPlus (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → logPlus M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ModP.Fbar p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ModP.Fbar p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ModP.Fbar p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => genPt p (fun _ : ι × Fin d => n) (ModP.Fbar p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, inclOf p _ _ (X (u j, i))) ^ g j) s,
        ev (ModP.Fbar p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def FintypeCardLe6 (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → FieldCriterion d ι κ n s k (B k) (B k)

def FintypeZeroLtImpFieldCriterion : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), 0 < k →
    FieldCriterion d ι κ n s (5 * k ^ 2) J₀ Q → FieldNumberFieldFinrankEqImp d ι κ n s k J₀ Q

def kappa31 (B f3 : ℕ → ℕ) (k : ℕ) : ℕ := (B (f3 k) + 1) * (f3 k + 1)

def ImpFintypeCardImp : Prop :=
  ∀ B f3 : ℕ → ℕ, FintypeCardLe2 B → PowLeAnd f3 → FintypeCardLe6 (kappa31 B f3)

end Arithmetic2.Roth2.Subspace2
