import Arithmetic.ExplicitBounds.Abc.Basic2

namespace ExplicitBounds2.Abc.AbcReduction
open Arithmetic2

private lemma le_logDepth_and_mul (j : ℕ) (hj : 2 ≤ j) : 4 ≤ logDepth j ∧ 86 * j + 11 ≤ 11 *
    (2 * logDepth j + 5) := by
  unfold logDepth
  omega

private lemma le_depth (j : ℕ) (hj : 2 ≤ j) : 16 ≤ depth j :=
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ logDepth j := Nat.pow_le_pow_right (by norm_num) (le_logDepth_and_mul j hj).1

private lemma numPowers_add_pow_mul (j : ℕ) : (numPowers j + 2) ^ 3 * (NParam j + 1) ≤ size j := by
  unfold size sizeBound
  omega

theorem paramsOk : ParamsOk := by
  intro j hj
  have hL := (le_logDepth_and_mul j hj).2
  have hm := le_depth j hj
  have x2 := numPowers_add_pow_mul j
  have hs : 289 ≤ (depth j + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ParamIneq NParam DParam twistBy numPowers
    generalize (depth j + 1) ^ 2 = s at hs ⊢
    generalize 2 * logDepth j + 5 = t at hL ⊢
    have key : j * (3092 * s + 1) ≤ 396 * s * t := by nlinarith
    nlinarith [key]
  · unfold twistBy
    omega
  · have hr : 3 * numPowers j + 5 ≤ (numPowers j + 2) ^ 3 := by
      generalize numPowers j = r
      have h4 : 2 ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc 3 * r + 5 ≤ 2 ^ 2 * (r + 2) := by norm_num; omega
        _ ≤ (r + 2) ^ 2 * (r + 2) := Nat.mul_le_mul_right _ h4
        _ = (r + 2) ^ 3 := by ring
    have : (numPowers j + 2) ^ 3 ≤ (numPowers j + 2) ^ 3 * (NParam j + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hN : depth j + 1 ≤ NParam j + 1 := by
      unfold NParam twistBy
      nlinarith
    have : NParam j + 1 ≤ (numPowers j + 2) ^ 3 * (NParam j + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega

end ExplicitBounds2.Abc.AbcReduction
