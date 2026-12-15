import Arithmetic.Roth.Subspace.OneAddListHeight

section

noncomputable section
namespace Arithmetic2.Roth2.Subspace2
open NumberField

def FieldNumberFieldFin6 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R) (x : Fin n → K), x ≠ 0 →
    (∀ w i, L (f3 w i) ⬝ᵥ x ≠ 0) → (∀ v ∈ T, ∀ i, L (f4 v i) ⬝ᵥ x ≠ 0) →
      0 < lhs L T f3 f4 x ∧
        Real.log (lhs L T f3 f4 x) = -((Module.finrank ℚ K : ℝ) * sumInfinitePlaceSum L T f3 f4 x)

def FieldNumberFieldFin7 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 → 0 < relativeLogHeight2 x

def FieldNumberFieldFin11 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)),
    0 ≤ listHeight2 L ∧ 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (prodMemAbsNorm T) ∧ ∀ r, affineHeight2 (L r) ≤ listHeight2 L

def FieldNumberFieldLeImpFin : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    FinsetFinAdd x → ∃ (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin (n + 1))
      (f4 : FinitePlace K → Fin n → Fin (n + 1)), Frames2 (eqZeroOrEqSucc n) T f3 f4 ∧
      Real.log (prodMemAbsNorm T) / (Module.finrank ℚ K : ℝ) = sumFinitePlaceExists x ∧
      ((n : ℝ) + 1) * affineHeight2 x - n * Real.log n ≤ sumInfinitePlaceSum (eqZeroOrEqSucc n) T f3 f4 (fun j : Fin n => x j.succ)

def FieldNumberFieldOne : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    FinsetFinAdd x →
      affineHeight2 (fun j : Fin n => x j.succ) ≤ affineHeight2 x ∧ affineHeight2 x ≤ affineHeight2 (fun j : Fin n => x j.succ) + Real.log n

def FieldNumberFieldEqZero : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), oneAddListHeight2_2 (eqZeroOrEqSucc (K := K) n) = 1 + Real.log |(discr K : ℝ)|

def maxMulAddOneMul (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  max (A n R d (2 * t + 1)) (2 * (t + 1) * n.choose 2 + 1)

def kappa40 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

end Arithmetic2.Roth2.Subspace2
