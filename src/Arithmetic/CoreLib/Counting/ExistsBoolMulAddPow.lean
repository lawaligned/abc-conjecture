module

public import Arithmetic.CoreLib.Counting.InlEqIndic
import Arithmetic.CoreLib.Counting.ExistsBoolMulAddPow2
import Arithmetic.CoreLib.Counting.ExistsBoolMulAddPowMulAddOne

@[expose] public section

namespace CoreLib.Counting
variable [Val] {D i x x' w s : ℕ} {p : AbbrevTriEq}
theorem existsBool_mul_add_pow3 (h : ExistsFinAdd D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    ExistsBoolImpBoolFin D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (boolImpGrid.nonempty_impImp h).elim fun S => boolImpGrid.existsBool_mul_add_pow S hx hs
theorem existsBool_mul_add_pow2 (h : ExistsFinAdd D i p x w s) (hs : w ≤ s) : ExistsBoolImp2 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (boolImpGrid.nonempty_impImp h).elim fun S => boolImpGrid.existsBool_mul_add_pow_mul_add_one S hs

end CoreLib.Counting
