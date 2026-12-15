import Arithmetic.G.EqGtDep
import Arithmetic.CoreLib.JetTheory.EqAbsEqMapZero

open scoped NNReal
noncomputable section
namespace Arithmetic2.G
open CoreLib CoreLib.NSAbsFinEq

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def eqAbsEqDep {A : Type} [CommRing A] (y : ι → A) : (bool dep → A) →+ (bool dep → A) where
  toFun := absEqGt dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [absEqGt]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [absEqGt, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem surjective_eqAbs_eq {A : Type} [CommRing A] (y : ι → A) :
    Function.Surjective (eqAbsEqDep (dep := dep) y) := fun v =>
  ⟨absEqGt dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [eqAbsEqDep, absEqGt]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem lt10 (hd : ∀ l, dep l ≤ n) (β : Struct4 dep) : Struct4.eq40 β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end Arithmetic2.G
