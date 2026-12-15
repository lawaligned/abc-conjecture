import Mathlib

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic2.DimCount

def fn75 (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j
def aux33 (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j
def div2 (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)))
def fn20 (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ∑' α : Fin m → ℕ, div2 p m T ^ fn75 p α
def mulExpSub (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def Holds (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * mulExpSub m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

def LeImpZero6 : Prop := ∀ (p m : ℕ) (T : ℝ), 2 ≤ p → 0 < T → fn20 p m T ≠ 0 ∧ fn20 p m T ≠ ⊤ ∧ ∃ μ : ℝ, 0 ≤ μ ∧
  p ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ ∧
  ∑' α : Fin m → ℕ, (aux33 p α : ℝ≥0∞) * div2 p m T ^ fn75 p α = ENNReal.ofReal μ * fn20 p m T

def LeImpZero8 : Prop := ∀ (p m g : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m →
  ∑' α : Fin m → ℕ, (if g < aux33 p α then div2 p m T ^ fn75 p α else 0) ≤ m * div2 p m T ^ g * fn20 p m T

def LeImpZero4 : Prop := ∀ (p m D i : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i →
  ∑' x : ℕ × ℕ × (Fin m → ℕ),
      (if D * p ^ m + (x.1 + 1) * (i * p ^ m + x.2.1) < aux33 p x.2.2 then div2 p m T ^ fn75 p x.2.2 else 0) ≤
    ENNReal.ofReal (p ^ m * mulExpSub m D i T) * fn20 p m T

abbrev AbcVars (p m N : ℕ) : Type :=
  {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + aux33 p x.2.1 + aux33 p x.2.2 ≤ N * p ^ m}
abbrev Imp7 (p m D i : ℕ) : Type := {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + aux33 p x.2.1 < (D + i) * p ^ m}
abbrev FinImpFinImpDiv (p m D i : ℕ) : Type :=
  {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < aux33 p x.2.1}

def LeImpLe5 : Prop := ∀ (q p m D i N : ℕ) (T : ℝ), 2 ≤ q → 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i → Holds q m D i N T →
  q * (∑' x : Imp7 p m D i, div2 p m T ^ (fn75 p x.1.2.1 + fn75 p x.1.2.2) +
      ∑' x : FinImpFinImpDiv p m D i, div2 p m T ^ (fn75 p x.1.2.1 + fn75 p x.1.2.2)) <
    ∑' x : AbcVars p m N, div2 p m T ^ (fn75 p x.1.2.1 + fn75 p x.1.2.2)

def LeImpHolds : Prop := ∀ h t : ℕ, 5 ≤ t →
  Holds 3 (2 ^ h) (4 * t * (h + 3)) t (8 * t * (h + 3) + 17 * t) (4 * t / Real.log 2)

def LeImpImpLeImpDefLeImp : Prop := LeImpZero8 → LeImpZero4
def LeImpImpLeImp : Prop := LeImpZero6 → LeImpZero4 → LeImpLe5

end Arithmetic2.DimCount
