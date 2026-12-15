module

public import Arithmetic.CoreLib.DegreeFn.OneNamespaceGlobalSystem
public import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
public import Arithmetic.CoreLib.DegreeFn.DataFinStructMul
public import Arithmetic.CoreLib.GlobalSystem.MassEqMass
public import Arithmetic.CoreLib.DegreeFn.NonemptyValLattice
import Arithmetic.CoreLib.NSDivMulPow.Lemmas
import Arithmetic.CoreLib.DegreeFn.DataFin
import Arithmetic.CoreLib.DegreeFn.SumMemPadicValInt
import Arithmetic.CoreLib.DegreeFn.DataFin2
import Arithmetic.CoreLib.DegreeFn.DataStruct

@[expose] public section

open Filter
namespace CoreLib.DegreeFn
variable {A : GlobalSystem} (d : DegreeFn A)

theorem struct53 : ∃ C, d.Struct65 C := by
  have h : ∀ᶠ C in atTop, d.Struct65 C := by
    filter_upwards [eventually_ge_atTop 0, d.varPath, d.fn34, d.finImp7, d.dataFin3, d.dataFin4, d.dataFin10, d.dataFin9,
      d.dataFin14, d.dataStruct2] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists

end CoreLib.DegreeFn
