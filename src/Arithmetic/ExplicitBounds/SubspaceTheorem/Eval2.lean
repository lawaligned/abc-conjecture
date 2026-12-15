import Arithmetic.ExplicitBounds.SubspaceTheorem.AbsInlKappa13KappaMul
import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMemRangeTeichmullerCoeff
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrimeFintypeDecidableEqField
import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMapRingHomAlgFin
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def eval₂MapComp2 (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    WittPt p (FinSubOne2 N q d (kappa5 N t) × Fin d) (Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin
        d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => m) (ModP.Fbar p) (l, x.2))
    (absInlKappa13KappaMul N q d t R B arg47 M M₀ n2 j₁ j₂ x.1)

def sumMapFbar3 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) :
    WittPt p (Fin N) (Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5
      N t) × Fin d => m)
    (a b) * genPt p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => m) (ModP.Fbar p) (FinSubOne3.y b j, i)

def inclOfFbarPowKappa12Mul (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (P : Alg (ModP.Fbar p) fun _ : Fin N => m) : Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N
        t) × Fin d => m :=
  inclOf p _ (ModP.Fbar p) (X (FinSubOne3.fn235, i)) ^ kappa12 N q d t *
    ev (ModP.Fbar p) (fun _ : Fin N => m) (sumMapFbar3 p N q d t m i a) P

def mapInvDef (σ : Fin d → (R →+* WittVector p (ModP.Fbar p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (ModP.Fbar p)) :=
  ((B f).map (σ i))⁻¹
end

def inclOfFbarProdFinPow (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 :=
  inclOf p _ (ModP.Fbar p) (∏ i : Fin d, X (FinSubOne3.fn235, i) ^ kappa12 N q d t * X (FinSubOne3.g, i) ^ kappa16 N q
          d t)

def inclOfFbarProd2 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (h : Fin d → MvPolynomial (Fin 2)
    (ModP.Fbar p)) :
    Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 :=
  inclOf p _ (ModP.Fbar p) (∏ i : Fin d, aeval ![X (FinSubOne3.a, i), X (FinSubOne3.fn145, i)] (h i))

def kappa12MulKappa13 (N q d t : ℕ) : ℕ :=
  (kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + kappa15 N q t + kappa20 N q t + 4) ^ 4

def kappa22DivDef (N q d t u : ℕ) : ℕ := kappa22 N q d t u / 2

def LeImpOne7 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (P : Alg (ModP.Fbar p) fun _ :
      Fin N => kappa10 N q t + 1)
    (γ : ℝ), P ∈ wtEq p _ _ 1 γ → γ ≤ kappa14 N q d t →
    (∀ f j, ev (ModP.Fbar p) _ (sumMapRingHomAlgFin p (ModP.Fbar p) (kappa10 N q t) N (mapInvDef p N q d σ B i
        f)) P ∈
      wtGE p _ _ (indWt {j}) (kappa9 N q t * kappa12 N q d t)) →
    ∃ R' : Alg (ModP.Fbar p) fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1,
      R' ∈ wtLE p _ _ 1 (kappa12MulKappa13 N q d t) ∧ R' ∈ wtLE p _ _ (fun x => absInlEq15 N q d t c h' x.1) (absZeroEqGtMul N
          q d t u h' 0 / d) ∧
      inclOfFbarPowKappa12Mul p N q d t (kappa10 N q t + 1) i a P - R' ∈
        relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1)) * wtLE p _ _ 1 (kappa12MulKappa13 N q d t)

def FactPrimeImpLe : Prop :=
  FactPrimeField16 → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact
      p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) (P : Alg (ModP.Fbar p) fun _ :
      Fin N => kappa10 N q t + 1)
    (γ : ℝ), P ∈ wtEq p _ _ 1 γ → γ ≤ kappa14 N q d t →
    (∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5 N t) →
      ev (ModP.Fbar p) _ (genPtFinAdd p (ModP.Fbar p) (kappa10 N q t) N e)
          (ev (ModP.Fbar p) _ (sumMapRingHomAlgFin p (ModP.Fbar p) (kappa10 N q t) N (mapInvDef p N q d σ B i
              f)) P) ∈
        restrictSupportAbsLeZeroSucc_pos p (ModP.Fbar p) (kappa10 N q t) N ((kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) *
            kappa12 N q d t +
          (kappa10 N q t + 1) * (kappa5 N t + 1))) →
    inclOfFbarPowKappa12Mul p N q d t (kappa10 N q t + 1) i a P ∈
      (Submodule.span (ModP.Fbar p) {inclOf p _ (ModP.Fbar p) (X (FinSubOne3.eq12, i)) ^ kappa12 N q d t} ⊔
        relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1))) * wtLE p _ _ 1 (kappa12MulKappa13 N q d t)

def LeImpOne3 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N),
    n2 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (ModP.Fbar p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ kappa16 N q d t) ∧
    inclOfFbarProdFinPow p N q d t * inclOfFbarProd2 p N q d t h ∈
      (nullEqFin2 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (absInlKappa13KappaMul N q d t R B arg47 M M₀ n2
          j₁ j₂)
          (absInlEq15 N q d t c h') (absZeroEqGtMul N q d t u h') (absZeroEqGtKappa12 N q d t u) 1 ⊔
        relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1))) *
        wtLE p _ _ 1 (kappa22DivDef N q d t u)

def FactPrimeCommRing3 : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector
      p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (x : FinSubOne2 N q d (kappa5 N t)) (i : Fin d), 1 ≤ kappa22 N q d t u →
    inclOf p (fun _ : FinSubOne3 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ModP.Fbar p)
            (map ((iterateFrobenius (ModP.Fbar p) p (kappa10 N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (absInlKappa13KappaMul N q d t R B arg47 M M₀ n2 j₁ j₂ x))) ∈
      relSpan p (ModP.Fbar p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (eval₂MapComp2 p N q d t σ B arg47 M M₀ n2 j₁ j₂ (kappa10 N q t + 1))

def FactPrimeImpFactPrime3 : Prop :=
  FactPrimeField12 → FactPrimeField16 → FactPrimeField22 → FactPrimeFieldCharPInfinite → FactPrimeCommRing3
      → LeImpOne7 → FactPrimeImpLe →
      LeImpOne3

def LeImpOne13 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (kappa12 N q d t + kappa16 N q d t) : ℕ) +
        4 * (kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) + kappa16 N q d t + 2) ≤ kappa22DivDef N q d t u ∧
      2 * kappa22DivDef N q d t u ≤ kappa22 N q d t u

def LeImpImpFactPrimeImpLeImp : Prop := LeImpOne3 → FactPrimeFintypeDecidableEqField → LeImpOne13 → FactPrimeCommRing3 → LeImpOne8

end ExplicitBounds2.SubspaceTheorem2
