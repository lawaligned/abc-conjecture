import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMemRangeTeichmullerCoeff
import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMapRingHomAlgFin

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial Arithmetic2
open scoped ENNReal

def pow3 (p : ℕ) {m : ℕ} (α : Fin (m + 1) → ℕ) : ℕ := ∑ j : Fin (m + 1), p ^ (j : ℕ) * α j

def sumFinAddOneImp (p m : ℕ) (θ c : ℝ) : ℝ≥0∞ :=
  ∑' α : Fin (m + 1) → ℕ, ENNReal.ofReal (Real.exp (-(c * pow3 p α / (θ * p ^ m))))

def LeImpZero7 : Prop := ∀ (p m : ℕ) (θ c : ℝ), 2 ≤ p → 0 < θ → 0 < c → sumFinAddOneImp p m θ 1 ≠ 0 ∧
    sumFinAddOneImp p m θ 1 ≠ ⊤ ∧
  sumFinAddOneImp p m θ c ≤ ENNReal.ofReal (Real.exp (2 * c / θ) / c ^ (m + 1)) * sumFinAddOneImp p m θ 1

def LeImpOne : Prop := ∀ (p N q b X m : ℕ) (θ : ℝ), 2 ≤ p → 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
    16 ≤ X →
  m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ → ∃ S : ℕ, (S : ℝ) ≤
      N * (m + 1) * (1 + 2 / X) * θ * p ^ m ∧
    q * ∑ i : Fin N, Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, pow3 p (a k) = S ∧
        (pow3 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} <
      Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, pow3 p (a k) = S}

def FactPrimeFieldCharPFin : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q b X m : ℕ) (θ : ℝ)
    (fn221 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)), 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
             16 ≤ X →
    m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ →
    ∃ (P₀ : Alg K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧
        P₀ ∈ wtEq p (fun _ : Fin N => m + 1) K 1 γ ∧
      γ ≤ N * (m + 1) * (1 + 2 / X) * θ ∧ ∀ f i,
          ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p K m N (fn221 f)) P₀ ∈
        wtGE p (fun _ : Fin N => m + 1) K (indWt {i}) ((m + 1) * (1 - 1 / X) * θ)

def FactPrimeField13 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
      (N m r c : ℕ)
    (u : Fin N → ι) (W : WittPt p (Fin N) (Alg K fun _ : ι => m + 1)) (Q : Alg K fun _ : Fin N => m + 1)
    (γ : ℝ), m ≤ r →
    (∀ k, ∀ l < m + 1, (W k).coeff l ∈ wtLE p (fun _ : ι => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) →
    Q ∈ wtLE p (fun _ : Fin N => m + 1) K 1 γ →
        (∀ k, Q ∈ wtGE p (fun _ : Fin N => m + 1) K (indWt {k}) c) →
    ∃ Q' ∈ wtLE p (fun _ : ι => m + 1) K 1 ((r + 1) * γ),
      ev K (fun _ : Fin N => m + 1) (fun k => genPt p (fun _ : ι => m + 1) K (u k) ^ r * W k) Q =
        (∏ k, inclOf p (fun _ : ι => m + 1) K (X (u k)) ^ ((r - m) * c)) * Q'

def _root_.ExplicitBounds2.SubspaceTheorem2.FactPrimeCommRing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r →
      ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p
        (u.coeff 0) ^ (r - m) * sumMemRange3 p r m u).coeff j

def FactPrimeImpFactPrimeDefLeImp : Prop := FactPrimeCommRing → FactPrimeField13
def LeImpImpLeImp2 : Prop := LeImpZero7 → LeImpOne
def LeImpImpFactPrime : Prop := LeImpOne → FactPrimeFieldCharPFin

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
