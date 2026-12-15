import Mathlib

section

noncomputable section
namespace Arithmetic2.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm2 (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finiteNorm2 (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeLogHeight2 (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm2 v x

def affineHeight2 (x : Fin n → K) : ℝ := Real.log (relativeLogHeight2 x) / (Module.finrank ℚ K : ℝ)

def formHeight2 (l : Fin n → K) : ℝ := affineHeight2 (Fin.cons 1 l : Fin (n + 1) → K)

def listHeight2 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight2 (L r)

def prodMemAbsNorm (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def oneAddListHeight2AddLog {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeight2 L + Real.log |(discr K : ℝ)| + Real.log (prodMemAbsNorm T)

def lhs {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (f3 w i) ⬝ᵥ x) / infiniteNorm2 w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (f4 v i) ⬝ᵥ x) / finiteNorm2 v x

def Frames2 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (f3 w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (f4 v i)

def FieldNumberFieldFinrank16 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R), Frames2 L T f3 f4 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T f3 f4 x ≤ relativeLogHeight2 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * oneAddListHeight2AddLog L T < affineHeight2 x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight2 y ≤ A * oneAddListHeight2AddLog L T

def LeImpExists5 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, FieldNumberFieldFinrank16 n R d t A

def LeImpFieldNumber2 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → FieldNumberFieldFinrank16 n R d t (A n R d t)

def ExistsImpComputable3 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ LeImpFieldNumber2 fun n R d t => A (n, R, d, t)

def FieldNumberFieldFinrank17 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R), Frames2 L T f3 f4 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T f3 f4 x ≤ relativeLogHeight2 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * oneAddListHeight2AddLog L T < affineHeight2 x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight2 y ≤ B * (1 + listHeight2 L)

def ExistsImpLeImpExists : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, FieldNumberFieldFinrank17 n R d t A (B n)

def LeImpFieldNumberDefExistsImp (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → FieldNumberFieldFinrank17 n R d t (A n R d t) (B n)

def ExistsImpComputable10 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    LeImpFieldNumberDefExistsImp (fun n R d t => A (n, R, d, t)) B

def iSupFinAbs (x : Fin n → ℤ) : ℝ := ⨆ i : Fin n, |(x i : ℝ)|

def oneAddListHeight2 {F : Type} [Field F] [NumberField F] {R : ℕ} (L : Fin R → Fin n → F) : ℝ :=
  1 + listHeight2 L + Real.log |(discr F : ℝ)|

def FieldNumberFieldFinrank (n R d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ)
    (L : Fin R → Fin n → F) (f : Fin n → Fin R), LinearIndependent F (fun i => L (f i)) →
    ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i : Fin n, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ ≤ iSupFinAbs x ^ (-(1 / ((t : ℝ) + 1))) →
      (A : ℝ) * oneAddListHeight2 L < Real.log (iSupFinAbs x) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (iSupFinAbs y) ≤ A * oneAddListHeight2 L

def LeImpExists3 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, FieldNumberFieldFinrank n R d t A

def LeImpFieldNumber5 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → FieldNumberFieldFinrank n R d t (A n R d t)

def ExistsImpComputable12 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ LeImpFieldNumber5 fun n R d t => A (n, R, d, t)

end Arithmetic2.Roth2.Subspace2
