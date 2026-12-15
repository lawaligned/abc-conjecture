module
public import Support.NSAux.Lemmas3
public import Support.NSAux.BoolCube
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace NSAux31
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype ι] [Inhabited V] {φ : FinFintypeImpAttributeFin K V → ℝ} {u v w : V}

lemma indic_eq_zero {p : Prop} (h : ¬ p) : (indic p : K) = 0 := by simp [h]

variable [DecidableEq ι]

end NSAux31
