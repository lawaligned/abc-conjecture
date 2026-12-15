import Arithmetic.CoreLib.JetTheory.FinrankSubFinrank
import Arithmetic.CoreLib.JetTheory.NumAtoms
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term finrankSubFinrank)

def logPlus (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

inductive Constraint (ι V : Type)
  | t (z : V) (T : Finset ι) (θ : ℝ)
  | c (ω : ι → ℝ≥0) (γ : ℝ)
namespace Constraint
variable {ι V : Type}
def IsValid (k : ℕ) : Constraint ι V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k
def Within (A : Set V) : Constraint ι V → Prop
  | .t z _ _ => z ∈ A
  | .c _ _ => True
end Constraint

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def constraintSpace : Constraint ι V → Submodule (ModP.Fbar p) (TruncDual p dep (ModP.Fbar p) N)
  | .t z T θ => annih p dep _ N (vanishAt dep _ (intPt p _ (y z)) (indWt T) (θ * N))
  | .c ω γ => annih p dep _ N (wtLT p dep _ (fun l => (ω l : ℝ)) (γ * N))
def relDim (x x' : Term (Constraint ι V)) : ℝ :=
  finrankSubFinrank (x.eval (constraintSpace p dep N y)) (x'.eval (constraintSpace p dep N y)) / Module.finrank (ModP.Fbar p) (TruncDual p dep (ModP.Fbar p) N)
end

structure Factor (ι V : Type) where
  ϖ : ι
  g : ℝ
  P : Term (Constraint ι V)
structure Rule (ι V : Type) where
  z : V
  T : Finset ι
  θ : ℝ
  ω : ι → ℝ≥0
  γ : ℝ
  pl : List (Factor ι V)
def Rule.S {ι V : Type} (r : Rule ι V) : Term (Constraint ι V) := .atom (.t r.z r.T r.θ)
def Rule.K {ι V : Type} (o : V) (r : Rule ι V) : Term (Constraint ι V) :=
  .foldrSupDef (.atom (.c r.ω r.γ)) (r.pl.map fun f => f.P ⊓ .atom (.t o {f.ϖ} (f.g + r.θ)))

structure Problem : Type 1 where
  ι : Type
  V : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  k : ℕ
  n : ℕ
  dep : ι → ℕ
  τ : ι → ℝ≥0
  o : V
  small : Set V
  rules : List (Rule ι V)
attribute [instance] Problem.fin Problem.dec
namespace Problem
variable (T : Problem)
structure WellFormed : Prop where
  card : Fintype.card T.ι ≤ T.k ∧ T.n ≤ T.k ∧ 0 < T.k
  ne : Nonempty T.ι
  dep : ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  tau : ∀ l, 2 / (T.k : ℝ) ≤ T.τ l ∧ (T.τ l : ℝ) ≤ 2 - 1 / T.k
  zero : T.o ∈ T.small
  size : (T.rules.map fun r => JetTheory.TransferProp.numAtoms (r.K T.o)).sum ≤ T.k
  rule : ∀ r ∈ T.rules, r.S.AllAtoms (Constraint.IsValid T.k) ∧ (r.K T.o).AllAtoms (fun a => a.IsValid T.k ∧ a.Within T.small) ∧
    ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g
end Problem

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
def relSpan (r : WittPt p κ (Alg K fun _ : ι => n)) : Submodule K (Alg K fun _ : ι => n) :=
  (wtGE p (fun _ : κ => n) K 1 1 ⊓ wtLE p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
def null (r : WittPt p κ (Alg K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → Alg K fun _ : ι => n) :
    ℕ → Submodule K (Alg K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => null r τ γ U j ⊔ wtLE p _ K 1 k ⊓ wtLE p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ relSpan p K n k r ⊔ null r τ γ U j) * wtLE p _ K 1 k
end
def SmallPoly {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop := F.totalDegree ≤ k ∧ ∀ a, Q * logPlus (F.coeff a) ≤ J

def IntCriterion (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, logPlus (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, SmallPoly k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, SmallPoly k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        logPlus (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (logPlus (eval z (u j f)) / J)) →
    M ≠ 0 → logPlus M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (ModP.Fbar p) n k (fun i => aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) (ρ i)) τ γ
        (fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (ModP.Fbar p) (fun _ : ι => n) (intPt p (ModP.Fbar p) z) F = 0

open NumberField in
def FieldCriterion (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ logPlus (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (logPlus (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → logPlus M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ModP.Fbar p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ModP.Fbar p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ModP.Fbar p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2)) 
          (fun l => genPt p (fun _ : ι × Fin d => n) (ModP.Fbar p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, inclOf p _ _ (X (u j, i))) ^ g j) s,
        ev (ModP.Fbar p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end Arithmetic2
