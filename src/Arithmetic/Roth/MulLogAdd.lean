import Arithmetic.Roth.IsHomogeneousAndSquarefree
import Arithmetic.Roth.EvalDefDefFact

section

namespace Arithmetic2.Roth2

def mulPowMul2 (n d t : ℕ) : ℕ := 32 * n * d ^ 2 * (t + 1)

def auxDegree (S N : ℕ) : ℕ := (N + 1) ^ 2 ^ S

def subOneMul (n d t : ℕ) : ℕ := (d - 1) * (n + 2) * (mulPowMul2 n d t + 1)

def auxDegreeMulSub (n d t : ℕ) : ℕ := auxDegree (2 * (n - 1)) (mulPowMul2 n d t) + subOneMul n d t + 4 * n

def mulAddMulAddDef (n d t : ℕ) : ℕ := 6 * auxDegreeMulSub n d t + mulPowMul2 n d t + 8 * (d + 2)

def addOneMul3 (J₀ Q k : ℕ) : ℕ := (J₀ + Q + 1) * (k + 1) ^ 2

def addOneMulAddPow (C d : ℕ) : ℕ := (C + 1) * (d + 2) ^ 2

def addOneMulAddDefMulLogEq (B : ℕ → ℕ) (n d t : ℕ) : ℕ := addOneMulAddPow (addOneMul3 (B (mulAddMulAddDef n d t)) (B (mulAddMulAddDef n d t)) (mulAddMulAddDef n d t)) d

def mulLogAdd (d t : ℕ) : ℕ := 12 * (Nat.log 2 d + 1) * (t + 1) ^ 2 + 2

def mulAddDefImpEq (t : ℕ) : ℕ := 12 * t + 11

def addMulMulLog (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ := (d + 4) * (C (mulLogAdd d t) d (mulAddDefImpEq t) + 8 * (d + 2) * (t + 1))

end Arithmetic2.Roth2

noncomputable section
namespace Arithmetic2.Roth2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

def absZeroEq3 : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]

def absZeroEqGtZero (K g : ℕ) : ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]

def absZeroEqGtAbs (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁

def ExistsMemNullFbarEq (p : ℕ) [Fact p.Prime] (n k K h : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (τ : Fin 3 → ℝ)
    (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (ModP.Fbar p) n k (fun j => aeval (genPt p (fun _ : Fin 3 => n) (ModP.Fbar p)) (subRenameCastSucc F j)) τ
      (absZeroEqGtAbs γ₀ γ₁)
      (fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (absZeroEq3 j f)) ^ absZeroEqGtZero K (3 * h) j f) 2,
    ev (ModP.Fbar p) (fun _ : Fin 3 => n) (intPt p (ModP.Fbar p) (evalDefDefFact F x y)) P ≠ 0

def MvPolynomialFinIsHomogeneousImpEvalDef (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousAndSquarefree d F → evalDefMvPolynomial F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ logPlus D ≤ k * (1 + Real.log (fn205 F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → evalDefMvPolynomial F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * D →
  ∀ (lam s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 →
    τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    ExistsMemNullFbarEq p n k K h F x y τ (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))

def OneLeAnd (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧
    κ * ((t₀ : ℝ) - 1) ≤ K + e + 1 ∧ (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1)

def LeImpLe3 (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, OneLeAnd n d (mulAddMulAddDef n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      MvPolynomialFinIsHomogeneousImpEvalDef n d (mulAddMulAddDef n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

def LeAndDefLeImp : Prop := LeImpLe3 LeAndMulSumMemOne

def LeImpLeImpOne (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousAndSquarefree d F → IsCoprimeImpEvalDef d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def ZeroLtImpZeroLt (d : ℕ) (κ C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → evalDefMvPolynomial F x y ≠ 0 →
    C * (1 + Real.log (fn205 F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ) * Real.log (min x y : ℝ) < Real.log |(evalDefMvPolynomial F x y : ℝ)|

def LeImpOneLe : Prop :=
  ∀ (n d k K h e t₀ J₀ Q : ℕ) (κ : ℝ), 3 ≤ d → OneLeAnd n d k K h e t₀ κ → MvPolynomialFinIsHomogeneousImpEvalDef n d k K h e t₀ κ →
    IntCriterion (Fin 3) Unit (Fin 2) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousAndSquarefree d F → evalDefMvPolynomial F 1 0 ≠ 0 → ZeroLtImpZeroLt d κ (addOneMul3 J₀ Q k) F

def LeImpMvPolynomial : Prop :=
  ∀ (d C : ℕ) (κ : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousAndSquarefree d F → evalDefMvPolynomial F 1 0 ≠ 0 → ZeroLtImpZeroLt d κ C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsHomogeneousAndSquarefree d F → IsCoprimeImpEvalDef d κ 0 (addOneMulAddPow C d) F

def ImpLeImpImp : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, LeImpLe2 C → LeImpPolynomialNat (addMulMulLog C)

end Arithmetic2.Roth2
