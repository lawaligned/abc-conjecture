import Arithmetic.Criterion
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def sumMapRingHomAlgFin (m N : ℕ) (fn221 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    WittPt p (Fin N) (Alg K fun _ : Fin N => m + 1) :=
  fun i => ∑ j, WittVector.map (C : K →+* Alg K fun _ : Fin N => m + 1) (fn221 i j) * genPt p (fun _ :
      Fin N => m + 1) K j

def genPtFinAdd (m N : ℕ) (e : Fin N → ℕ) : WittPt p (Fin N) (Alg K fun _ : Fin (N + 1) => m + 1) :=
  fun i => genPt p (fun _ : Fin (N + 1) => m + 1) K 0 ^ e i * genPt p (fun _ : Fin (N + 1) => m +
      1) K i.succ

def restrictSupportAbsLeZeroSucc_pos (m N : ℕ) (s : ℝ) : Submodule K (Alg K fun _ : Fin (N + 1) => m + 1) :=
  restrictSupport K {a | s ≤ (a ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) / (p : ℝ) ^ m}
end

def FactPrimeField12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q r₁ b c' l m T : ℕ)
    (fn221 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)),
    1 ≤ N → r₁ < p → 8 * (q + 1) * N ≤ 2 ^ b → 8 * (q + 1) * N * 2 ^ N * 2 ^ ((b + 1) *
        N) ≤ 2 ^ c' →
    m = 4 ^ ((l + 3 + b + 1) / 2) - 1 → (m + 1) * (m + 2) ≤ T →
    ∃ (P₀ : Alg K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ wtEq p (fun _ : Fin N => m +
        1) K 1 γ ∧
      γ ≤ N * (l + 3 + (b + 1 + 2 * c')) * T ∧
      (∀ f i, ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p K m N (fn221 f)) P₀ ∈
        wtGE p (fun _ : Fin N => m + 1) K (indWt {i}) ((l + 3) * T)) ∧
      ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ i, e i ≤ r₁) →
        ev K (fun _ : Fin N => m + 1) (genPtFinAdd p K m N e) (ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin
            p K m N (fn221 f)) P₀) ∈
          restrictSupportAbsLeZeroSucc_pos p K m N ((((l + 1) * (∑ i, e i : ℕ) : ℝ) - l - 3 - (b + 1 + 2 * c')) * T)

def FactPrimeField16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N r₁ m c : ℕ) (fn221 : Matrix (Fin N)
      (Fin N) (WittVector p K))
    (e : Fin N → ℕ) (P : Alg K fun _ : Fin N => m + 1) (σ : ℝ), fn221.det.coeff 0 ≠ 0 → (∀ i, e i ≤ r₁) →
    ev K (fun _ : Fin N => m + 1) (genPtFinAdd p K m N e) (ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p K
        m N fn221) P) ∈
      restrictSupportAbsLeZeroSucc_pos p K m N σ →
    ∀ I : Mon fun _ : Fin N => m + 1, wdeg p 1 I ≤ c →
      ev K (fun _ : Fin N => m + 1) (genPtFinAdd p K m N e)
          (ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p K m N fn221) (D p K I P)) ∈
        restrictSupportAbsLeZeroSucc_pos p K m N (σ - (m + 1) * (r₁ + 1) * c)

def FactPrimeField22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N m : ℕ) (fn221 : Matrix (Fin N) (Fin N)
      (WittVector p K))
    (P : Alg K fun _ : Fin N => m + 1) (δ c : ℝ), fn221.det.coeff 0 ≠ 0 →
    (∀ j, ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p K m N fn221) P ∈ wtGE p (fun _ : Fin N => m + 1) K
        (indWt {j}) δ) →
    ∀ I : Mon fun _ : Fin N => m + 1, wdeg p 1 I ≤ c → ∀ j,
      ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p K m N fn221) (D p K I P) ∈
        wtGE p (fun _ : Fin N => m + 1) K (indWt {j}) (δ - c)

end ExplicitBounds2.SubspaceTheorem2
