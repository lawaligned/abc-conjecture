module
public import Support.NSAux.ExistsFinImpAndEq.OfData

@[expose] public section

namespace NSAux31
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z D : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype D] [Inhabited V] {φ : FinFintypeImpAttributeFin K V → ℝ} {u v w : V}

lemma pow_eq_pow4 (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = 2 ^ (k : ℝ) := by simp

end NSAux31
