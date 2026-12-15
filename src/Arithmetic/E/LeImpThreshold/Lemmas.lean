import Arithmetic.AbcStatement.Tower
import Arithmetic.E.RatCriterion
import Arithmetic.E.NSAddOneAdd.Defs

namespace Arithmetic2.E
open NSFactPrimeField AbcStatement2

namespace LeImpThreshold

theorem tower2_add_le_tower2_add (h y c : ℕ) : tower2 h y + c ≤ tower2 h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower2 h y := Nat.two_pow_pos _
    rw [tower2, pow_add]
    nlinarith

theorem tower2_le_tower2_2 (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower2 h y ≤ tower2 h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (tower2_add_le_tower2_add h y c)

theorem le_tower2 (h y : ℕ) : y ≤ tower2 h y := by
  simpa using (Nat.le_add_left y _).trans (tower2_add_le_tower2_add h 0 y)

def Pred2 (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower2 h (y + c)

variable {h y c c' a b : ℕ}

theorem Pred2.mono (ha : Pred2 h y c a) (hc : c ≤ c') : Pred2 h y c' a :=
  ha.trans (tower2_le_tower2_2 (h + 2) (Nat.add_le_add_left hc y))
theorem Pred2.aux217 (ha : Pred2 h y c a) (hb : b ≤ a) : Pred2 h y c b := hb.trans ha
theorem pred24 (ha : a ≤ 2 ^ (y + c)) : Pred2 h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (le_tower2 (h + 1) _))
theorem pred_zero2 (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : Pred2 h y 0 a :=
  pred24 (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem Pred2.pow (ha : Pred2 h y c a) (e : ℕ) : Pred2 h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (tower2_add_le_tower2_add h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem Pred2.mul (ha : Pred2 h y c a) (hb : Pred2 h y c' b) : Pred2 h y (max c c' + 2) (a * b) :=
  (Pred2.pow (a := 2 ^ 2 ^ tower2 h (y + max c c')) le_rfl 2).aux217
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem Pred2.add (ha : Pred2 h y c a) (hb : Pred2 h y c' b) : Pred2 h y (max c c' + 2) (a + b) := by
  refine (Pred2.pow (a := 2 ^ 2 ^ tower2 h (y + max c c')) le_rfl 2).aux217
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem Pred2.exp (ha : Pred2 h y c a) : Pred2 (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem Pred2.up (ha : Pred2 h y c a) : Pred2 (h + 1) y c a := ha.exp.aux217 Nat.lt_two_pow_self.le
theorem Pred2.aux375 (ha : Pred2 (h + 1) y c a) (hb : Pred2 h y c' b) : Pred2 (h + 1) y (max c c' + 2) (a ^ b) :=
  (Pred2.mul (a := 2 ^ 2 ^ tower2 h (y + c)) le_rfl hb).exp.aux217
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem Pred2.aux4 (ha : Pred2 h y c a) : Pred2 h (y + c) 0 a := ha
theorem Pred2.pred_add2 (ha : Pred2 h (y + c) c' a) : Pred2 h y (c + c') a := by
  rwa [Pred2, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : Pred2 h y 0 k)
include hy hk

omit hy hk

theorem addOne_add_one_le (S N : ℕ) : NSAddOneAdd2.addOnePowDef S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [NSAddOneAdd2.addOnePowDef]
  | succ S ih =>
    rw [NSAddOneAdd2.addOnePowDef, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [NSAddOneAdd2.addOneMulDefEq, NSAddOneAdd2.addOnePowDef]
    nlinarith

end LeImpThreshold
open LeImpThreshold

end Arithmetic2.E
