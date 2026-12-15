module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Support.Comp.Encode
public import Support.NSExistsFinsetLe.CentralizerRangeEq
public import Support.Fn.EqGtInlLemmaImp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Support.Comp.InvFunEncodeLemma

@[expose] public section
set_option linter.unusedSectionVars false
namespace NSLeMulImp
class Val where
  K : Type
  [oneLe7 : Field K]
  [addLePow : Fintype K]
attribute [instance] Val.oneLe7 Val.addLePow
open Finset NSAux31 Classical
open W (F)
open Comp (Unary encode encode_eq_sum_mul_prj encode_lt_pow_prj)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end NSLeMulImp
