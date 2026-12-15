module

public import Arithmetic.CoreLib.Counting.FintypeZeroIsValidImp

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure Struct23 (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  mulLe : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma pow_le_pow_mul5 (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

lemma aux12 {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    Struct23 c d a I (2 ^ ((c + 3) * I)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ ((c + 3) * I) := ⟨_, rfl⟩
  have e : (c + 3) * I = c * I + 3 * I := add_mul ..
  have h6 : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact pow_le_pow12 (by omega)
  have zc : c ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact (pow_le_pow_mul5 c I).trans (pow_le_pow12 (by omega))
  have mulDefEqFieldSub : 2 ≤ z := le_trans (pow_le_pow12 hI : 2 ^ 1 ≤ _) (h6.trans_eq (pow_one z))
  have : Fact (2 ≤ z) := ⟨mulDefEqFieldSub⟩
  have impPolynomialMvPolynomial : z ≤ z ^ 1 := (pow_one z).ge
  have field58 : I ≤ z ^ 1 := Nat.lt_two_pow_self.le.trans h6
  have h8 : d * 2 ≤ z ^ (d + 2) := mul_le_pow_add5 (le_pow26 _) (le_pow26 _)
  have top : ∀ {t i}, t ≤ z ^ i → i ≤ 2 * c + 2 * d + 20 → t ≤ 2 ^ (a * I) := fun h h' =>
    (h.trans (pow_le_pow11 h')).trans (by
      rw [hz, ← pow_mul, mul_right_comm]
      exact pow_le_pow12 (Nat.mul_le_mul_right _ ha))
  rw [← hz]
  refine ⟨mulDefEqFieldSub, fun α hα => ?_, h6.trans_eq (pow_one z), top (mul_le_pow_add5 (mul_le_pow_add5 (mul_le_pow_add5 (le_pow26 c) field58) h8) impPolynomialMvPolynomial) (by omega),
    top (mul_le_pow_add5 (mul_le_pow_add5 (mul_le_pow_add5 zc (le_pow26 c)) h8) (add_le_pow_add3 impPolynomialMvPolynomial le_rfl)) (by omega),
    top (mul_le_pow_add5 (mul_le_pow_add5 (le_pow26 c) h6) impPolynomialMvPolynomial) (by omega), top (mul_le_pow_add5 (mul_le_pow_add5 (le_pow26 d) h8) impPolynomialMvPolynomial) (by omega),
    top (add_le_pow_add3 (add_le_pow_add3 (add_le_pow_add3 (mul_le_pow_add5 zc (add_le_pow_add3 impPolynomialMvPolynomial le_rfl)) (le_pow26 1)) (mul_le_pow_add5 (le_pow26 d) (mul_le_pow_add5 (le_pow26 2) impPolynomialMvPolynomial))) le_rfl)
      (by omega)⟩
  rw [hz, e, pow_add]
  refine Nat.mul_le_mul (pow_le_pow_mul5 c I) (le_trans ?_ (pow_le_pow12 (by omega : I + 2 ≤ _)))
  have : 0 < 2 ^ I := by positivity
  rw [pow_add]
  omega

lemma le_mul_pow_mul_and {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y) (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have h0 : 0 < α ^ 2 * y := by positivity
  have t1 : α ^ 2 * y * 2 ^ (c * I + f * I) ≤ 2 ^ T' :=
    (Nat.mul_le_mul_left _ (pow_le_pow12 (by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha))).trans h
  obtain ⟨s, rfl⟩ : ∃ s, T' = s + f * I := Nat.exists_eq_add_of_le' (le_of_add_le_right
    ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ h0).trans t1)))
  rw [pow_add 2, pow_add 2 s, ← mul_assoc, Nat.mul_le_mul_right_iff (by positivity)] at t1
  refine ⟨s, rfl, lt_of_lt_of_le ?_ t1⟩
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by nlinarith) hy) (pow_le_pow_mul5 c I)
    (by positivity)

end
end CoreLib.Counting.NSAux
