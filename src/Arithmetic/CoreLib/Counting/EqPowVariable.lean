module

public import Arithmetic.CoreLib.Counting.IndicEqOneIff

@[expose] public section

namespace CoreLib.Counting.Log2

def LePowDef (x n : ℕ) : Prop := x ≤ 2 ^ n
def Pred53 (x n : ℕ) : Prop := 2 ^ n ≤ x
def EqPowVariable (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem EqPowVariable.up (h : EqPowVariable x n) : LePowDef x n := le_of_eq h
theorem EqPowVariable.lo (h : EqPowVariable x n) : Pred53 x n := ge_of_eq h

theorem le110 (hx : LePowDef x n) (hy : Pred53 y m) (h : n ≤ m) : x ≤ y :=
  (hx.trans (Nat.pow_le_pow_right two_pos h)).trans hy
theorem lt7 (hx : LePowDef x n) (hy : Pred53 y m) (h : n < m) : x < y :=
  (Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right one_lt_two h)).trans_le hy
theorem LePowDef.mono (hx : LePowDef x n) (h : n ≤ m) : LePowDef x m := hx.trans (Nat.pow_le_pow_right two_pos h)
theorem Pred53.mono (hx : Pred53 x n) (h : m ≤ n) : Pred53 x m := (Nat.pow_le_pow_right two_pos h).trans hx
theorem LePowDef.aux217 (hy : LePowDef y n) (h : x ≤ y) : LePowDef x n := h.trans hy
theorem Pred53.aux217 (hx : Pred53 x n) (h : x ≤ y) : Pred53 y n := hx.trans h

theorem LePowDef.trivObj : LePowDef 0 0 := Nat.zero_le _
theorem LePowDef.one_one : LePowDef 1 0 := le_rfl
theorem LePowDef.one_one2 : LePowDef 2 1 := le_rfl
theorem LePowDef.lePow_ofNat (n : ℕ) : LePowDef (OfNat.ofNat n) (OfNat.ofNat n) := Nat.lt_two_pow_self.le
theorem LePowDef.pow7 (n : ℕ) : LePowDef (2 ^ n) n := le_rfl
theorem LePowDef.add (hx : LePowDef x n) (hy : LePowDef y m) : LePowDef (x + y) (max n m + 1) := by
  have := hx.mono (le_max_left n m)
  have := hy.mono (le_max_right n m)
  unfold LePowDef at *
  omega
theorem LePowDef.mul (hx : LePowDef x n) (hy : LePowDef y m) : LePowDef (x * y) (n + m) := (Nat.mul_le_mul hx hy).trans_eq (pow_add ..).symm
theorem LePowDef.pow (hx : LePowDef x n) (k : ℕ) : LePowDef (x ^ k) (k * n) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul' ..).symm
theorem LePowDef.aux104 (hx : LePowDef x n) (hy : Pred53 y m) : LePowDef (x / y) (n - m) := by
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ y * 2 ^ (n - m) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hy
theorem LePowDef.log_le (hx : LePowDef x n) : Nat.log 2 x ≤ n := (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
theorem LePowDef.dimOf (hx : LePowDef x n) (hn : LePowDef (n + 1) m) : LePowDef (dimOf x) (3 * m) :=
  (hn.aux217 (Nat.succ_le_succ hx.log_le)).pow 3

theorem Pred53.aux256 (h : 1 ≤ x) : Pred53 x 0 := h
theorem Pred53.aux9 (h : Pred53 x n) : 1 ≤ x := (Nat.two_pow_pos n).trans_le h
theorem Pred53.pow7 (n : ℕ) : Pred53 (2 ^ n) n := le_rfl
theorem Pred53.mul (hx : Pred53 x n) (hy : Pred53 y m) : Pred53 (x * y) (n + m) := (pow_add ..).trans_le (Nat.mul_le_mul hx hy)
theorem Pred53.pow (hx : Pred53 x n) (k : ℕ) : Pred53 (x ^ k) (k * n) :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left hx k)
theorem Pred53.aux104 (hx : Pred53 x n) (hy : LePowDef y m) (h0 : 0 < y) (h : m ≤ n) : Pred53 (x / y) (n - m) := by
  refine (Nat.le_div_iff_mul_le h0).2 (le_trans ?_ hx)
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
theorem Pred53.dimOf (x : ℕ) : Pred53 (dimOf x) 0 := Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem max_add_eq_max (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
theorem add_max_eq_max (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by omega
theorem mul_max_eq_max (a b c : ℕ) : c * max a b = max (c * a) (c * b) := (Nat.mul_max_mul_left ..).symm

macro "tac_with_reducible" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply EqPowVariable.up; assumption) | exact LePowDef.trivObj | exact LePowDef.one_one | exact LePowDef.one_one2 | exact LePowDef.lePow_ofNat _
  | apply LePowDef.add | apply LePowDef.mul | exact LePowDef.pow7 _ | apply LePowDef.pow | (apply LePowDef.aux104; on_goal 2 => assumption))
macro "tac_with_reducible2" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply EqPowVariable.lo; assumption) | apply Pred53.mul | exact Pred53.pow7 _ | apply Pred53.pow)

end CoreLib.Counting.Log2
