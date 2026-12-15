import Arithmetic.ZeroLeLogarithmicRadical
import Arithmetic.Roth.CoefficientNorm
import Arithmetic.Roth.Defs

section

namespace Arithmetic2.Roth2

def mulAddMul5 (δ n : ℕ) : ℕ := (3 * δ + 4) * (n + 1)
def addMulAddAdd (δ n : ℕ) : ℕ := (δ + mulAddMul5 δ n + 2) ^ 8
def addOneDefAddOneImp (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (addMulAddAdd δ n) + 1
def addOneDef (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (addMulAddAdd δ n) + 1
def oneAddMul (C0 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C0 1 1 d n + 4 * d * (n + 1) + 4
def oneAddMulAddOne (C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C1 1 1 d n + 4 * (d + 1) * (n + 1)
def powAddMulRoth2Section (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (C0 2 3 6 n + 2 * C1 2 3 6 n)

end Arithmetic2.Roth2

noncomputable section
namespace Arithmetic2.Roth2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

def subRenameCastSucc (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ

def mulCastSuccDef (i : Fin 2) (σ : ℤ) : ℕ → Unit → MvPolynomial (Fin 3) ℤ := fun _ _ => C σ * X (Fin.castSucc i)

def evalDefDefFact (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ := ![x, y, evalDefMvPolynomial Φ x y]

def ExistsMemNull (p : ℕ) [Fact p.Prime] (k K : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (i : Fin 2) (σ x y : ℤ)
    (τ : Fin 3 → ℝ) (γ : ℝ) : Prop :=
  ∃ F ∈ null p (ModP.Fbar p) 2 k (fun j => aeval (genPt p (fun _ : Fin 3 => 2) (ModP.Fbar p)) (subRenameCastSucc Φ j)) τ
      (fun _ => γ) (fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (mulCastSuccDef i σ j f)) ^ K) 1,
    ev (ModP.Fbar p) (fun _ : Fin 3 => 2) (intPt p (ModP.Fbar p) (evalDefDefFact Φ x y)) F ≠ 0

def MvPolynomialFinData2 (a b δ k K : ℕ) (e μ : ℝ) : Prop :=
  ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ → ∃ D : ℤ, D ≠ 0 ∧ logPlus D ≤ k * (1 + Real.log (fn205 Φ)) ∧
    ∀ (i : Fin 2) (σ x y : ℤ), (σ = 1 ∨ σ = -1) → x ≠ 0 → y ≠ 0 → evalDefMvPolynomial Φ x y ≠ 0 →
    ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * evalDefMvPolynomial Φ x y * D →
    ∀ (s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ a * s → 0 ≤ τ 1 → τ 1 ≤ b * s → 0 ≤ τ 2 →
      τ 2 ≤ δ * s → ExistsMemNull p k K Φ i σ x y τ (s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ)

def LeAndLe (a b δ n k K : ℕ) (e μ : ℝ) : Prop :=
  3 ≤ k ∧ δ ≤ k ∧ K ≤ k ∧ 0 < μ ∧ (δ : ℝ) * μ ≤ a * K + e ∧
    e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (sqrtMulAdd a b δ + 1 / ((n : ℝ) + 1))

def ZeroLtImp11 : Prop :=
  ∀ a b δ n : ℕ, 0 < a → a ≤ b → a + b < δ → 1 / ((n : ℝ) + 1) ≤ δ - sqrtMulAdd a b δ →
    ∃ (K : ℕ) (e μ : ℝ), LeAndLe a b δ n (addMulAddAdd δ n) K e μ ∧ MvPolynomialFinData2 a b δ (addMulAddAdd δ n) K e μ

def ZeroLtImp7 : Prop :=
  ∀ (a b δ n k K J₀ Q : ℕ) (e μ : ℝ), 0 < a → a ≤ b → a + b < δ → LeAndLe a b δ n k K e μ →
    MvPolynomialFinData2 a b δ k K e μ → IntCriterion (Fin 3) Unit Unit 2 1 k J₀ Q →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ → Pred66 a b δ (1 / ((n : ℝ) + 1)) (J₀ + 1) (Q + 1) Φ

def ZeroLtImpLeImpDefEq : Prop := ZeroLtImpLeSub → LeImpZero3
def LeImpImpLeImpDefZeroLt : Prop := LeImpZero3 → LeImpZero2
def ZeroLtImpZeroLtDefEq : Prop := ZeroLtImpLeSub → ZeroLtImp13
def ZeroLtImp15 : Prop :=
  ∀ β r3 : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → FinImpOnePow β r3 → FinImpZeroNeZero β r3 ∧ FinImpZero β r3
def ImpOneDivImpLeImpOneAdd : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, OneDivAdd2 C0 C1 → LeImpOneDivAdd (oneAddMul C0) (oneAddMulAddOne C1)
def ImpOneDivImp : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, OneDivAdd2 C0 C1 → OneDivAdd (powAddMulRoth2Section C0 C1)

end Arithmetic2.Roth2
