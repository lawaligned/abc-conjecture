import Arithmetic.ExplicitBounds.SubspaceTheorem.Eval

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2

theorem mul_add_mul_add_le_pow_div (S a b c e g : ℕ) (hS : 10 ≤ S) (ha : a ≤ S) (hbc : b + c ≤ S)
    (h6 : e + g + c + 2 ≤ S) :
    a * (b + c) + 4 * (e + g + c + 2) ≤ S ^ 8 / 2 ∧ 2 * (S ^ 8 / 2) ≤ S ^ 8 := by
  refine ⟨?_, Nat.mul_div_le (S ^ 8) 2⟩
  rw [Nat.le_div_iff_mul_le two_pos]
  have h1 : a * (b + c) ≤ S * S := Nat.mul_le_mul ha hbc
  have h4 : 4 * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
  have h8 : 4 ≤ S ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hS 6)
  have h9 : S * S * 4 ≤ S ^ 8 := by
    calc S * S * 4 ≤ S * S * S ^ 6 := Nat.mul_le_mul_left _ h8
      _ = S ^ 8 := by ring
  omega

theorem leImp22 : LeImpOne14 := by
  intro N q d t u _ _
  simp only [divDefEq, addMulAddAddMulAddAdd]
  refine mul_add_mul_add_le_pow_div _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> omega

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
