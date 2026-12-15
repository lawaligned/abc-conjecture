import Arithmetic.ExplicitBounds.CountingFieldsBounds.AtMost
import Arithmetic.ExplicitBounds.CountingFieldsBounds.ClassGroupTorsionWith
import Arithmetic.ExplicitBounds.NSFieldNumberField.FieldNumber4
import Arithmetic.ExplicitBounds.NSFieldNumberField.FieldNumber6
import Arithmetic.ExplicitBounds.NSFieldNumberField.FieldNumber

section

namespace ExplicitBounds2.CountingFieldsBounds2.NSZeroLtImp
open CountingFields2

theorem unramifiedOutsideWith2_addOne_and {C : ℕ → ℕ} (core : ZeroLtImpLeImp C) :
    UnramifiedOutsideWith2 (addOne3 C) ∧ DiscriminantMultiplicityWith2 (addOne3 C) ∧
      NearlyLinearWith2 (addOne3 C) ∧ MalleUpperWith2 (addOne3 C) ∧
      ClassGroupTorsionWith2 (torsionBound (addOne3 C)) :=
  have h := fn102 core
  ⟨h, discriminantMultiplicityWith2 h, nearlyLinearWith2 h, malleUpperWith2
      (NSFieldNumberField.NSFieldCharZero.fieldNumber32 NSFieldNumberField.NSFieldCharZero.fieldNumber7
          NSFieldNumberField.NSFieldCharZero.fieldNumber19) h,
    classGroupTorsionWith2 (zeroLt_torsionBound h)⟩

end ExplicitBounds2.CountingFieldsBounds2.NSZeroLtImp
