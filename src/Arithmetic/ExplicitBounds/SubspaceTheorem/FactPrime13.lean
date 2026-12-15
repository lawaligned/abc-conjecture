import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrimeAdd
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime9
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime8
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime18
import Arithmetic.ExplicitBounds.SubspaceTheorem.FactPrime17
import Arithmetic.ExplicitBounds.RothTheorem.FactPrime8

namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
theorem auxDegree : FactPrimeAdd := by
  intro m N p _ hp K _ _ Q γ h₀ h₁ h₂
  have e : ExplicitBounds2.RothTheorem2.addPowMulAddDef (2 * (m + 1 - 1)) N = (N + 2 * m + 4) ^ (4 * m + 2) := by
    rw [show 4 * m + 2 = 2 * (2 * m) + 2 by ring]
    rfl
  obtain ⟨h, δ, a, b, c, f⟩ :=
    ExplicitBounds2.RothTheorem2.factPrime44 (m + 1) N p m.succ_pos (e ▸ hp) K Q γ h₀ h₁ h₂
  refine ⟨h, δ, a, b, e ▸ c, ?_⟩
  convert f using 2
  push_cast
  ring

theorem factPrime130 : FactPrimeFieldCharPInfinite := factPrime108 auxDegree factPrime28
    factPrime111 factPrime57 factPrime31

end ExplicitBounds2.SubspaceTheorem2

