import Arithmetic.Roth.Subspace.FiniteNorm

namespace Arithmetic2.Roth2.Subspace2

def singleBound2 (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

def LeImpSingleBound2Eq : Prop := LeImpFieldNumberDefExistsImp singleBound2 fun n => 4 ^ n * (n + 1) ^ 2

end Arithmetic2.Roth2.Subspace2
