import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldKappaMulMulAdd
import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMemRangeTeichmullerCoeff
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrimeFintypeDecidableEqField
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrimeField

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def eval₂MapCompEqGt (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    WittPt p (FinSubOne N q d × Fin d) (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => genPt p (fun _ : FinSubOneFinSub N q d × Fin d => m) (ModP.Fbar p) (l, x.2))
    (fieldKappaMulMulAdd N q d t R B arg47 M M₀ n2 j₁ j₂ x.1)

def sumMapFbar (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p)) :
    WittPt p (Fin N) (Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : ModP.Fbar p →+* Alg (ModP.Fbar p) fun _ :
      FinSubOneFinSub N q d × Fin d => m)
    (a b) * genPt p (fun _ : FinSubOneFinSub N q d × Fin d => m) (ModP.Fbar p) (FinSubOneFinSub.y b j, i)

def inclOfFbarPow (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
    (P : Alg (ModP.Fbar p) fun _ : Fin N => m) : Alg (ModP.Fbar p) fun _ :
        FinSubOneFinSub N q d × Fin d => m :=
  inclOf p _ (ModP.Fbar p) (X (FinSubOneFinSub.fn235, i)) ^ mulMulAddAdd N q d t *
    ev (ModP.Fbar p) (fun _ : Fin N => m) (sumMapFbar p N q d m i a) P

def mapInvDefFactPrime (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (ModP.Fbar p)) :=
  ((B f).map (σ i))⁻¹
end

def inclOfFbarProd (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1 :=
  inclOf p _ (ModP.Fbar p) (∏ i : Fin d, X (FinSubOneFinSub.fn235, i) ^ mulMulAddAdd N q d t * X (FinSubOneFinSub.g, i) ^ addMulMulAddDef N q d t)

def inclOfFbarProdFinAeval (p : ℕ) [Fact p.Prime] (N q d t : ℕ)
    (h : Fin d → MvPolynomial (Fin 2) (ModP.Fbar p)) :
    Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1 :=
  inclOf p _ (ModP.Fbar p) (∏ i : Fin d, aeval ![X (FinSubOneFinSub.a, i), X (FinSubOneFinSub.fn145, i)] (h i))

def mulMulMulAdd (N q d t : ℕ) : ℕ :=
  (mulMulAddAdd N q d t * (field25 N q d t + 1) + mulKappa9Add N q d t + kappa9MulMulAdd N q t + mulDefMulMul N q t + 4) ^ 4

def divDefEq (N q d t u : ℕ) : ℕ := addMulAddAddMulAddAdd N q d t u / 2

def LeImpOne6 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], addMulAddAddMulAddAdd N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
      (P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1)
    (γ : ℝ), P ∈ wtEq p _ _ 1 γ → γ ≤ mulKappa9Add N q d t →
    (∀ f j, ev (ModP.Fbar p) _ (sumMapRingHomAlgFin p (ModP.Fbar p) (mulAddPowMul N q t) N
        (mapInvDefFactPrime p N q d σ B i f)) P ∈
      wtGE p _ _ (indWt {j}) (kappa9 N q t * mulMulAddAdd N q d t)) →
    ∃ R' : Alg (ModP.Fbar p) fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1,
      R' ∈ wtLE p _ _ 1 (mulMulMulAdd N q d t) ∧ R' ∈ wtLE p _ _ (fun x => absInlEq12 N q d t c h' x.1)
          (absZeroEq24 N q d t u h' 0 / d) ∧
      inclOfFbarPow p N q d t (mulAddPowMul N q t + 1) i a P - R' ∈
        relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1)) * wtLE p _ _ 1 (mulMulMulAdd N q d t)

def FactPrimeImpFactPrime : Prop :=
  FactPrimeField13 → FactPrimeField22 → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime],
      addMulAddAddMulAddAdd N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (ModP.Fbar p))
      (P : Alg (ModP.Fbar p) fun _ : Fin N => mulAddPowMul N q t + 1)
    (γ : ℝ), P ∈ wtEq p _ _ 1 γ → γ ≤ mulKappa9Add N q d t →
    (∀ f j, ev (ModP.Fbar p) _ (sumMapRingHomAlgFin p (ModP.Fbar p) (mulAddPowMul N q t) N
        (mapInvDefFactPrime p N q d σ B i f)) P ∈
      wtGE p _ _ (indWt {j}) (kappa9 N q t * mulMulAddAdd N q d t + 1)) →
    inclOfFbarPow p N q d t (mulAddPowMul N q t + 1) i a P ∈
      (Submodule.span (ModP.Fbar p) {inclOf p _ (ModP.Fbar p) (X (FinSubOneFinSub.eq12, i)) ^ mulMulAddAdd N q d t} ⊔
        relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))) * wtLE p _ _ 1 (mulMulMulAdd N q d t)

def LeImpOne5 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], addMulAddAddMulAddAdd N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N),
    n2 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (ModP.Fbar p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ addMulMulAddDef N q d t) ∧
    inclOfFbarProd p N q d t * inclOfFbarProdFinAeval p N q d t h ∈
      (nullEqFin4 p N q d σ (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u) (fieldKappaMulMulAdd N q d t R B arg47 M M₀ n2 j₁ j₂)
          (absInlEq12 N q d t c h') (absZeroEq24 N q d t u h') (absZeroEq13 N q d t u) 1 ⊔
        relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
          (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))) *
        wtLE p _ _ 1 (divDefEq N q d t u)

def FactPrimeCommRingFinImp : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
      (σ : Fin d → (R →+* WittVector p (ModP.Fbar p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (x : FinSubOne N q d) (i : Fin d), 1 ≤ addMulAddAddMulAddAdd N q d t u →
    inclOf p (fun _ : FinSubOneFinSub N q d × Fin d => mulAddPowMul N q t + 1) (ModP.Fbar p)
            (map ((iterateFrobenius (ModP.Fbar p) p (mulAddPowMul N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (fieldKappaMulMulAdd N q d t R B arg47 M M₀ n2 j₁ j₂ x))) ∈
      relSpan p (ModP.Fbar p) (mulAddPowMul N q t + 1) (addMulAddAddMulAddAdd N q d t u)
        (eval₂MapCompEqGt p N q d t σ B arg47 M M₀ n2 j₁ j₂ (mulAddPowMul N q t + 1))

def FactPrimeImpFactPrime4 : Prop :=
  FactPrimeFieldCharPFin → FactPrimeField13 → FactPrimeField22 → FactPrimeFieldCharPInfinite → FactPrimeCommRingFinImp → LeImpOne6 →
      FactPrimeImpFactPrime → LeImpOne5

def LeImpOne14 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (mulMulAddAdd N q d t + addMulMulAddDef N q d t) : ℕ) +
        4 * (absZeroEq12 N q d t u (d + 1) + mulAbsZeroSub N q d t u (d + 1) + addMulMulAddDef N q d t + 2) ≤ divDefEq N q d t u ∧
      2 * divDefEq N q d t u ≤ addMulAddAddMulAddAdd N q d t u

def LeImpImpFactPrime2 : Prop := LeImpOne5 → FactPrimeFintypeDecidableEqField → LeImpOne14 → FactPrimeCommRingFinImp → LeImpOne4

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
