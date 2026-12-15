import Arithmetic.CountingFields.TorsionBound
import Arithmetic.ExplicitBounds.NSFieldNumberField.IntegralIsIntegralZero
import Arithmetic.ExplicitBounds.NSFieldCharZero.FamEqElimAbs
import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEqFinrankEq

section

noncomputable section
namespace Arithmetic2.V.NSExistsFiniteImp2
open NumberField Module AbcStatement2 Polynomial Matrix
open Fintype (card)

def def2 {Φ : Type} {s : ℕ} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : ℚ := (Matrix.of fun a k => μ (I k) a).det

def InfinitePlaceImpFin {Φ : Type} {s : ℕ} (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) : Prop :=
  ∀ (a : InfinitePlace ℚ → Fin s → Φ) (b : FinitePlace ℚ → Fin s → Φ), (∀ w, def2 μ (a w) ≠ 0) →
    (∀ w, def2 μ (b w) ≠ 0) → Arithmetic2.V.sumInfinitePlaceMult (def2 μ) (fun I k => f (I k)) a b ≤ V

def PrimeImpPadicNorm {Φ : Type} {s : ℕ} (M : ℕ) (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (v : Fin s → ℚ) : Prop :=
  ∀ (φ : Φ) (q : ℕ), q.Prime → padicNorm q (v ⬝ᵥ μ φ) ≤ if q ∣ M ∨ padicNorm q (f φ) = 1 then 1 else q

def FintypeImpFinImpSingle : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (ν : Φ → Fin s → ℚ) (V : ℝ),
  (∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν)) →
  (∀ b : Nat.Primes → Fin s → Φ, (∀ q, def2 ν (b q) ≠ 0) → ∑ᶠ q, Real.log (ExplicitBounds2.NSFieldCharZero2.elimAbsEq (some q) (def2 ν (b q))) ≤ V) →
    ∃ (C : ℕ) (cl : (Fin s → ℤ) → Fin C), (C : ℝ) ≤ Real.exp V ∧
      ∀ y y', cl y = cl y' → ∀ φ, ∃ t : ℤ, (fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ = t

def FintypeImpFinImpFin : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) (M ρ C : ℕ)
  (of_exists10 : (Fin s → ℚ) → Fin C), (∀ φ, f φ ≠ 0) → 0 < M → InfinitePlaceImpFin f μ V → C * M * Real.exp V < ρ ^ s →
    ∃ v v', v ≠ v' ∧ of_exists10 v = of_exists10 v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧ PrimeImpPadicNorm M f μ (v - v')

def FieldNumberFieldRingHom2 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, ExplicitBounds2.NSFieldNumberField.PrimeImpNot m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨ ∃ z, ExplicitBounds2.NSFieldNumberField.IntegralIsIntegralZero m π z ∧
      ‖z‖ ≤ Real.exp ((2 * (n + 1) + ExplicitBounds2.NSOneLeOne.mulAddOnePowDef (n + 1) : ℕ) * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def ExistsFiniteImpFamEq : Prop := ExplicitBounds2.NSFieldCharZero2.NSExistsFiniteImp.ExistsFinitePlaceEquiv → ExplicitBounds2.NSFieldCharZero2.NSFamEqElim.FamEqElimAbs → FintypeImpFinImpSingle → FintypeImpFinImpFin

end Arithmetic2.V.NSExistsFiniteImp2
