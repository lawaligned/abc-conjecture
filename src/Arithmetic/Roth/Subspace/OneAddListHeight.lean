import Arithmetic.Roth.Subspace.FiniteNorm

section

noncomputable section
namespace Arithmetic2.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def oneAddListHeight2_2 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := 1 + listHeight2 L + Real.log |(discr K : ℝ)|

def sumInfinitePlaceSum {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  ((∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm2 w x / w (L (f3 w i) ⬝ᵥ x))) +
    ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm2 v x / v (L (f4 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ)

def FieldNumberFieldFinrank14 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight2 y ≤ A * oneAddListHeight2_2 L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * oneAddListHeight2_2 L < affineHeight2 x →
      ∀ (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R),
        Frames2 L T f3 f4 →
        sumInfinitePlaceSum L T f3 f4 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight2 x +
          (n.choose 2 : ℝ) * (Real.log (prodMemAbsNorm T) / (Module.finrank ℚ K : ℝ))

def LeImpExistsFieldNumberDef : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, FieldNumberFieldFinrank14 n R d t A
def LeImpFieldNumber3 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → FieldNumberFieldFinrank14 n R d t (A n R d t)
def ExistsImpComputable4 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ LeImpFieldNumber3 fun n R d t => A (n, R, d, t)

def FieldNumberFieldFinrank20 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight2 y ≤ B * (1 + listHeight2 L) → y ⬝ᵥ x ≠ 0) → (A : ℝ) * oneAddListHeight2_2 L < affineHeight2 x →
      ∀ (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R),
        Frames2 L T f3 f4 →
        sumInfinitePlaceSum L T f3 f4 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight2 x +
          (n.choose 2 : ℝ) * (Real.log (prodMemAbsNorm T) / (Module.finrank ℚ K : ℝ))

def ExistsImpLe : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, FieldNumberFieldFinrank20 n R d t A (B n)
def LeImpFieldNumber (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → FieldNumberFieldFinrank20 n R d t (A n R d t) (B n)
def ExistsImpComputable6 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    LeImpFieldNumber (fun n R d t => A (n, R, d, t)) B

def sumFinitePlaceExists (x : Fin (n + 1) → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if ∃ i j, v (x i) ≠ v (x j) then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ)

def FinsetFinAdd (x : Fin (n + 1) → K) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0

def eqZeroOrEqSucc (n : ℕ) : Fin (n + 1) → Fin n → K :=
  fun r j => if r = 0 ∨ r = j.succ then 1 else 0

def FieldNumberFieldFinrank31 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → FinsetFinAdd x →
      (A : ℝ) * oneAddListHeight2_2 (eqZeroOrEqSucc (K := K) n) < affineHeight2 (fun j : Fin n => x j.succ) →
      ∀ (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin (n + 1))
        (f4 : FinitePlace K → Fin n → Fin (n + 1)), Frames2 (eqZeroOrEqSucc n) T f3 f4 →
        sumInfinitePlaceSum (eqZeroOrEqSucc n) T f3 f4 (fun j : Fin n => x j.succ) ≤
          ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight2 (fun j : Fin n => x j.succ) +
            (n.choose 2 : ℝ) * (Real.log (prodMemAbsNorm T) / (Module.finrank ℚ K : ℝ))

def LeImpExists2 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, FieldNumberFieldFinrank31 n d t A
def LeImpDef (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → FieldNumberFieldFinrank31 n d t (A n d t)
def ExistsImpComputable2 : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ LeImpDef fun n d t => A (n, d, t)

def FinImpFinInjectiveImp {q : ℕ} (L : Fin q → Fin n → K) : Prop :=
  ∀ s : Fin n → Fin q, Function.Injective s → LinearIndependent K fun i => L (s i)

def sumFinitePlaceMin {q : ℕ} (L : Fin q → Fin n → K) (x : Fin n → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      (∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)))) / (Module.finrank ℚ K : ℝ)

def FieldNumberFieldFinrank25 (n q d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin q → Fin n → K, FinImpFinInjectiveImp L → ∀ x : Fin n → K, x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight2 y ≤ A * oneAddListHeight2_2 L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * oneAddListHeight2_2 L < affineHeight2 x →
      ((q : ℝ) - n - 1 / ((t : ℝ) + 1)) * affineHeight2 x ≤ sumFinitePlaceMin L x

def LeImpExists4 : Prop := ∀ n q d t : ℕ, 2 ≤ n → ∃ A : ℕ, FieldNumberFieldFinrank25 n q d t A
def Le3 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n q d t : ℕ, 2 ≤ n → FieldNumberFieldFinrank25 n q d t (A n q d t)
def ExistsImpComputableAndEq : Prop := ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ Le3 fun n q d t => A (n, q, d, t)

def FieldNumberFieldFinrank26 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → FinsetFinAdd x →
      affineHeight2 x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * sumFinitePlaceExists x + A * (1 + Real.log |(discr K : ℝ)|)

def LeImpExists6 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, FieldNumberFieldFinrank26 n d t A
def LeImpFieldNumber6 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → FieldNumberFieldFinrank26 n d t (A n d t)
def ExistsImpComputable11 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ LeImpFieldNumber6 fun n d t => A (n, d, t)

end Arithmetic2.Roth2.Subspace2
