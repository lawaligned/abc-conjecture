import Arithmetic.Variants.ExplicitInequalities.ImpComputable
import Arithmetic.ExplicitBounds.NSFieldNumberField.IntegralIsIntegralZero
import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEqFinrankEq

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2.NSFieldNumberField2
open Arithmetic2 Arithmetic2.Variants2 Arithmetic2.Variants2.ExplicitInequalities2 Arithmetic2.Variants2.ExplicitInequalities2.Torsion2 NumberField Module

def FieldNumberFieldRingHomFinrankEq (c : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ)
  (m : ℕ), finrank ℚ K = n + 1 → (∀ x, NSFieldNumberField.PrimeImpNot m (σ x)) → ∃ α : (Fin (n + 1) →
      Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, NSFieldNumberField.IntegralIsIntegralZero m π z ∧ ‖z‖ ≤ Real.exp (c n * (1 + Real.log |(discr K : ℝ)|)) ∧ z
          0 = σ (α π)

def FinAddOne2 (J₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n c g : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ),
  (J₀ n c g : ℝ) ≤ J → ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, NSFieldNumberField.IntegralIsIntegralZero m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ)
        ≤
        Real.exp (J / (g + 1))

def mulAddOneAddOne (n : ℕ) : ℕ := 2 * (n + 1) + NSOneLeOne.mulAddOnePowDef (n + 1)

def powMulPowSubOne (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  2 ^ d ^ d * 3 ^ (J₀ (d - 1) (c (d - 1)) (d ^ d * (g + 1) - 1) + 1)

def ImpFieldNumberImpFieldNumberImp : Prop := ∀ (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ), NSFieldNumberField.FieldNumberFieldRingHomPrimeImp →
  FieldNumberFieldRingHomFinrankEq c → FinAddOne2 J₀ → ZeroLtImpLeImp (powMulPowSubOne c J₀)

end ExplicitBounds2.CountingFieldsBounds2.NSFieldNumberField2
