import Arithmetic.ExplicitBounds.RothTheorem.DefMapAlgebraFact
import Arithmetic.AuxPoly.FactPrime12

namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2

theorem factPrime44 : FactPrimeImp := by
  intro n N p _ hn hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have le : AuxPoly.auxDegree 2 m (N + 1) ≤ addPowMulAddDef (2 * m) N :=
    calc _ ≤ (N + 2 * m + 4) * (N + 2 * m + 4) * (N + 2 * m + 4) ^ (2 * m) *
          (N + 2 * m + 4) ^ (2 * m) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
            (Nat.pow_le_pow_left (by omega) _)
      _ = (N + 2 * m + 4) ^ (2 * (2 * m) + 2) := by generalize N + 2 * m + 4 = x; ring
  obtain ⟨h, δ, a, b, c, e⟩ := AuxPoly.elim p K 2 m (N + 1) Q γ (by omega) (le.trans_lt hp) h₀
    h₁ (h₂.trans (Nat.cast_le.2 (Nat.le_succ N)))
  refine ⟨h, δ, a, b, c.trans le, ?_⟩
  convert e using 2
  push_cast
  ring

end ExplicitBounds2.RothTheorem2
