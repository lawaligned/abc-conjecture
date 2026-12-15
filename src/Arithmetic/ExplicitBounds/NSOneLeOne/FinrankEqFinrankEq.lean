import Arithmetic.CoreLib.ModP.Fbar
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
import Arithmetic.Criterion
import Arithmetic.CoreLib.JetTheory.FinrankSubFinrank
import Arithmetic.CoreLib.JetTheory.NumAtoms
import Arithmetic.NSFactPrimeField.FinPowAddOneNamespace
import Arithmetic.ZeroLeLogarithmicRadical
import Arithmetic.FintypeCardLe
import Arithmetic.CoreLib.JetTheory.NeZeroAndIsHomogeneousOfExistsFact
import Arithmetic.CoreLib.JetTheory.LogRadicalMulEq
import Arithmetic.AbcStatement.Radical
import Arithmetic.CoreLib.Defs

section

noncomputable section

namespace ExplicitBounds2.NSOneLeOne

open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField

def mulAddOnePowDef (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def mulAddPowDefMulAdd (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def mulAddPowMulAdd (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def mulAddOne10 (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (mulAddPowMulAdd k k + mulAddPowDefMulAdd k + mulAddOnePowDef k)

def oneDivMul (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem pow_le_mulAdd (k : ℕ) : k ^ 2 ≤ mulAddOne10 k := by
  have : 0 < mulAddOnePowDef k := by unfold mulAddOnePowDef; positivity
  calc k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
    _ ≤ mulAddOne10 k := by unfold mulAddOne10; nlinarith

structure Finrank_eqFinrankEq (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  finrank_eq : Module.finrank ℚ F = d
  monic : f.Monic
  natDegree_eq : f.natDegree = d
  aeval_eq_zero : Polynomial.aeval θ f = 0
  linearIndependent : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  mulAddMul8 : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne_zero : Δ ≠ 0
  logPlusLeMulAdd : Arithmetic2.logPlus Δ ≤ mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F
  logPlusCoeffLe : ∀ i, Arithmetic2.logPlus (f.coeff i) ≤ mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F
  logMaxOneLeMulAdd : Real.log (max 1 (house (θ : F))) ≤ mulAddOnePowDef d * Arithmetic2.NSFactPrimeField.oneAddLog4 F
  mul_eq_sum_mem : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  field74 :
    ∀ x a, Arithmetic2.logPlus (co x a) ≤ Real.log (max 1 (house (x : F))) + mulAddOnePowDef d *
        Arithmetic2.NSFactPrimeField.oneAddLog4 F

def sumMem {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def zeroLeEval {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type}
    (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) :
    MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def MemNullEqUnitFbar (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (ρ' : κ → MvPolynomial ι ℤ) (τ' : ι → ℝ) (γ' : ℕ → ℝ)
    (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ Arithmetic2.null (φ := Unit) p (ModP.Fbar p) n k
      (fun i => aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) (ρ' i)) τ' γ'
      (fun j _ => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (ModP.Fbar p) (fun _ : ι => n) (intPt p (ModP.Fbar p) z') G = 0

def MemNullEq (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (ModP.Fbar p))) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ Arithmetic2.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ModP.Fbar p) n k
      (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
        (fun l => genPt p (fun _ : ι × Fin d => n) (ModP.Fbar p) (l, q.2)) (ρ q.1))
      (fun q => τ q.1) γ (fun j _ => (∏ i, inclOf p _ _ (X (u j, i))) ^ g j) s,
    ev (ModP.Fbar p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end ExplicitBounds2.NSOneLeOne
