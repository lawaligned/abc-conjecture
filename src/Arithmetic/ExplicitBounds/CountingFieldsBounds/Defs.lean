import Arithmetic.ExplicitBounds.NSFieldNumberField.LiftDefSubfields
import Arithmetic.ExplicitBounds.NSOneLeOne.FinrankEqFinrankEq

section

noncomputable section

namespace ExplicitBounds2.CountingFieldsBounds2.NSPowMulAdd

def powMulAddOneAdd (g : ℕ) : ℕ := g ^ g * (g + 1) + 2 * g + NSOneLeOne.mulAddOnePowDef g

end ExplicitBounds2.CountingFieldsBounds2.NSPowMulAdd

end

end
