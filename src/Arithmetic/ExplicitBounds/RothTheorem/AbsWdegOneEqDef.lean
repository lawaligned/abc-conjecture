import Arithmetic.ExplicitBounds.RothTheorem.DefMapAlgebraFact

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

def eqZeroOneZeroDef : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0

def absWdegOneEqDef (p n : ℕ) (e : ℝ) : Set (Mon (defMapAlgebraFact n)) := {a | wdeg p 1 a = e}

def absWdegOne (p n : ℕ) (e ν : ℝ) : Set (Mon (defMapAlgebraFact n)) := {a | wdeg p 1 a = e ∧ wdeg p eqZeroOneZeroDef a < ν}

def FactPrimeWittVector : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (ModP.Fbar p)),
      (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : Alg (ModP.Fbar p) (defMapAlgebraFact n) →ₐ[ModP.Fbar p] Alg (ModP.Fbar p) (defMapAlgebraFact n),
        Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : Alg (ModP.Fbar p) (defMapAlgebraFact n)), Q ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1 γ →
        σ Q ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1 γ) ∧
      ∀ (t : ℝ) (Q : Alg (ModP.Fbar p) (defMapAlgebraFact n)),
        Q ∈ spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (genPt p (defMapAlgebraFact n) (ModP.Fbar p) 0) t →
        σ Q ∈ spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n α β) t

def FactPrimeOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d e ν : ℕ), 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * sumMemRangeMulSub n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    d * (absWdegOne p n e ν).ncard < (absWdegOneEqDef p n e).ncard

end ExplicitBounds2.RothTheorem2
