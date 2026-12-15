import Arithmetic.ExplicitBounds.SubspaceTheorem.OneAddLogAbsDiscr
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

def FieldNumberFieldFinImpNe : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (μ : K), μ ≠ 0 →
      affineHeight2 (μ • x) = affineHeight2 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin R)
      (f4 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) (μ : K), μ ≠ 0 →
      lhs L T f3 f4 (μ • x) = lhs L T f3 f4 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
      0 < relativeLogHeight2 x ∧ 0 ≤ affineHeight2 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) (x : Fin n → K) (e : Fin m ↪ Fin n),
      (fun i => x (e i)) ≠ 0 → affineHeight2 (fun i => x (e i)) ≤ affineHeight2 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (h : ℝ), x ≠ 0 →
      (∀ j, IsIntegral ℤ (x j)) → (∀ j, house (x j) ≤ Real.exp h) → affineHeight2 x ≤ h) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (r : Fin R),
      L r ≠ 0 → affineHeight2 (L r) ≤ formHeight2 (L r) ∧ formHeight2 (L r) ≤ listHeight2 L) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)), 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (prodMemAbsNorm T) ∧
      0 ≤ listHeight2 L ∧ 1 ≤ oneAddListHeight2AddLog L T) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin R)
      (f4 : FinitePlace K → Fin n → Fin R), Frames2 L T f3 f4 →
      ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
        (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentAndMem (ImpImp4.eqInfEq L T f3 f4) a b x lam →
        (∀ k, 0 < lam k) ∧ Monotone lam)

end ExplicitBounds2.SubspaceTheorem2
