import Arithmetic.ExplicitBounds.NSFieldCharZero.ExistsFinitePlaceEquiv
import Arithmetic.ExplicitBounds.NSFieldCharZero.ImpFieldChar

section

noncomputable section
namespace ExplicitBounds2.NSFieldCharZero2.NSFamEqElim
open Module AbcStatement2 Filter NSFieldCharZero2.NSExistsFiniteImp

def fam (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

def FamEqElimAbs : Prop := (∀ w x, fam w x = elimAbsEq w x) ∧ (∀ q, IsNonarchimedean (fam (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (elimAbsEq w x)).Finite ∧ ∑ᶠ w,
    Real.log (elimAbsEq w x) = 0 ∧ ∑ᶠ w, |Real.log (elimAbsEq w x)| ≤ 2 * ht x

end ExplicitBounds2.NSFieldCharZero2.NSFamEqElim
