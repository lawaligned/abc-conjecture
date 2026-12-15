module
public import Support.NSAux.ExistsFinImpAndEq.OfData
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace NSAux31
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def oneOne (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma subOne_add_eq_subOne_mul_subOne (x x' y : BoolCube n) : subOnePow K n (x + x') y = subOnePow K n x y * subOnePow K n x' y := by
  have : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  simp only [subOnePow, Pi.add_apply, add_mul, sum_add_distrib]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, this, ← neg_one_pow_eq_pow_mod_two]
lemma subOne_eq_subOne2 (x y : BoolCube n) : subOnePow K n x y = subOnePow K n y x := by simp only [subOnePow, mul_comm]
lemma subOne_add_eq_subOne2 (x y y' : BoolCube n) : subOnePow K n x (y + y') = subOnePow K n x y * subOnePow K n x y' := by
  simp only [subOne_eq_subOne2 x, subOne_add_eq_subOne_mul_subOne]
lemma subOne_eq_oneOne (x y : BoolCube n) : ∃ b, subOnePow K n x y = oneOne K b :=
  (neg_one_pow_eq_or K _).elim (⟨true, ·⟩) (⟨false, ·⟩)
lemma subOne_mul_subOne_eq (x y : BoolCube n) : subOnePow K n x y * subOnePow K n x y = 1 := by
  obtain ⟨b, h⟩ := subOne_eq_oneOne (K := K) x y; cases b <;> simp [h, oneOne]
lemma sum_pow_inv_mul (h2 : (2:K) ≠ 0) (x y : BoolCube n) :
    ∑ t, (2 ^ n)⁻¹ * subOnePow K n x t * subOnePow K n t y = indic (x = y) := by
  simp only [mul_assoc, ← mul_sum, subOne_eq_subOne2 _ y]
  by_cases h : x = y
  · simp [h, subOne_mul_subOne_eq, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e : subOnePow K n (x + y) (Pi.single i 1) = -1 := by
    have : ∀ a b : ZMod 2, a ≠ b → (a + b).val = 1 := by decide
    simp [subOnePow, Pi.single_apply, this _ _ hi]
  have := Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun t => subOnePow K n (x + y) t
  simp only [Equiv.coe_addRight, subOne_add_eq_subOne2, e, ← sum_mul] at this
  simp only [← subOne_add_eq_subOne_mul_subOne, h, indic_false_eq_zero]
  rw [(mul_eq_zero.1 (show 2 * ∑ t, subOnePow K n (x + y) t = 0 by linear_combination -this)).resolve_left
    h2, mul_zero]

end NSAux31
