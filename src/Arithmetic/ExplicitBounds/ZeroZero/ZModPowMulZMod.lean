import Arithmetic.ExplicitBounds.ZeroZero.EvalValueEqMap
import Arithmetic.ExplicitBounds.ZeroZero.ExistsEqOfExistsPrimesFrame
import Arithmetic.ExplicitBounds.ZeroZero.NonemptyRepStruct
import Arithmetic.ExplicitBounds.ZeroZero.IsUniformEqGtAbsFalse
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.ProblemZero2
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.ProblemWell

namespace ExplicitBounds2.ZeroZero2

theorem zMod_pow_mul_zMod {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  push_cast at h₂ ⊢
  rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]

end ExplicitBounds2.ZeroZero2
