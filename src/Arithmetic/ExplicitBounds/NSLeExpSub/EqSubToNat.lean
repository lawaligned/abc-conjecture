import Arithmetic.ExplicitBounds.NSLeExpSub.ExistsDerivationEq

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

def absZeroEq11 (P : fn3 k F) (g : F) : ℕ → F
  | 0 => g
  | n + 1 => (absZeroEq11 P g n - algebraMap k F (P.ev (absZeroEq11 P g n))) / P.u

def eqSubToNat (P : fn3 k F) (g : F) : k :=
  let N : ℕ := (-P.fn66 g).toNat + 1
  P.ev (absZeroEq11 P (g * P.u ^ N) (N - 1))

variable (k) in
def mul3 (x : F) (P : fn3 k F) (h : F) : k := eqSubToNat P (h * existsDerivationEq k P.u x)

end ExplicitBounds2.NSLeExpSub
