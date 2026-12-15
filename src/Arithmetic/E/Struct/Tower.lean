import Mathlib

namespace Arithmetic2.E.Struct64

def tower2 : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ tower2 m n

end Arithmetic2.E.Struct64
