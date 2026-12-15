module

public import Arithmetic.CoreLib.Networks.BoolAbbrevFinset

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset BitIdx} {E : Finset ℝ}

abbrev eqGtEq7 (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (E : Finset ℝ) (j n : ℕ) (τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ) :
    (BoolAbbrevFinset E → Fin n → StructVariableDef ρ κ I j) → ℚ :=
  eq7 (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (eq21 s I E j) n τ

def absInlFalse3 (s : ImpImp4 BitIdx ρ κ) (I : Finset BitIdx) (E : Finset ℝ) (j : ℕ) : BoolAbbrevFinset E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i - logRatioDivMul (s.x i) I j
  | _, _ => 0

abbrev inlFalseInl (τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ) (i : κ) : ℕ := τ (.inl false) (.inl i)
abbrev fn27 (τ : BoolAbbrevFinset E → κ ⊕ ρ → ℕ) (r : ρ) : ℕ := τ (.inl true) (.inr r)

end CoreLib.Networks
