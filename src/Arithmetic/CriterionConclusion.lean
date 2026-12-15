import Arithmetic.ZeroLeLogarithmicRadical

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term finrankSubFinrank)

def absZeroEq2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, M => 2 * M + absZeroEq2 l (8 * (2 * M + 1) ^ 2)

def mulSectionVariable (d n M : ℕ) : ℕ := absZeroEq2 (n * d) M

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

def LogPlusLeMul (s k Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ l, logPlus (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) ∧
  (∀ i, SmallPoly k Q J (ρ i) ∧ eval z (ρ i) = 0) ∧
  (∀ j < s, (∀ f, SmallPoly k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        logPlus (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (logPlus (eval z (u j f)) / J))

def MemNullFbar (n s k p : ℕ) [Fact p.Prime] (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ F ∈ null p (ModP.Fbar p) n k (fun i => aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) (ρ i)) τ γ
        (fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (ModP.Fbar p) (fun _ : ι => n) (intPt p (ModP.Fbar p) z) F = 0
end

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)

def absEqGtVanishAtDep : Constraint ι V → Submodule (ModP.Fbar p) (TruncJets p dep (ModP.Fbar p) N)
  | .t z T θ => (vanishAt dep _ (intPt p _ (y z)) (indWt T) (θ * N)).comap (TruncJets p dep (ModP.Fbar p) N).subtype
  | .c ω γ => (wtLT p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (TruncJets p dep (ModP.Fbar p) N).subtype

def absAtomEqGtAbsEq : Term (Constraint ι V) → Submodule (ModP.Fbar p) (TruncJets p dep (ModP.Fbar p) N)
  | .atom a => absEqGtVanishAtDep p dep N y a
  | .sup x x' => absAtomEqGtAbsEq x ⊓ absAtomEqGtAbsEq x'
  | .inf x x' => absAtomEqGtAbsEq x ⊔ absAtomEqGtAbsEq x'
end

end Arithmetic2.ConstantTuple
