import Arithmetic.E.NSAddOneAdd.Defs

namespace Arithmetic2.AuxPoly

def auxDegree (r m N : ℕ) : ℕ := (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)

def fn259 (d n M : ℕ) : ℕ := (n - 1).factorial * (2 * n * d * M + 1) ^ n

def auxDegreeMulAdd (s m l : ℕ) : ℕ := auxDegree 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))

def auxDegreeAddOneAdd (l : ℕ) : ℕ := auxDegreeMulAdd (E.NSAddOneAdd2.addOneAddMulDef + 2) (E.NSAddOneAdd2.fn81 l) l

end Arithmetic2.AuxPoly

open MvPolynomial
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

def FactPrimeLtImpField (d : ℕ) : Prop :=
  ∀ (n M p : ℕ) [Fact p.Prime], fn259 d n M < p → ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (θ : ℝ)
    (Q : Alg K (constDep d n)), 0 < θ → Q ∈ wtLE p _ K 1 (M * θ) →
    (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ fn259 d n M) → Q ∈ vanishAt _ K (intPt p K ω) 1 θ) → Q = 0

def FactPrimeLt (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : Alg K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ wtLE p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ vanishAt dep K (intPt p K fun l => eval ω (Ξ l)) (indWt T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ vanishAt dep K (intPt p K fun l => eval z (Ξ l)) (indWt T) θ'

def AlgConstDepAdd (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∀ (r m N : ℕ) (Q : Alg K (constDep r (m + 1))) (γ : ℝ), 1 ≤ N → auxDegree r m N < p → Q ≠ 0 → Q ∈ wtEq p _ K 1 γ → γ ≤ N →
    ∃ (h : MvPolynomial (Fin r) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ auxDegree r m N ∧
      inclOf p _ K h ∈ spanAbsExistsMonDep p (2 * (r * m) + 1 + r) Q

def FactPrimeFieldCharPDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], AlgConstDepAdd p K

def FactPrimeField15 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ fn163 p K m r l (8 * (m + 1) ^ 2 : ℕ) s

def ZeroLtImpFactPrimeImp : Prop := ∀ s m l : ℕ, 0 < s → FactPrimeField15 s m l → NSFactPrimeField.FactPrimeFieldInfiniteCharP (s + 1) l m (auxDegreeMulAdd s m l)

end Arithmetic2.AuxPoly
