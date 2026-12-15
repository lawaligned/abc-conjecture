import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Arithmetic.ExplicitBounds.NSCommRingFin.ExistsFact

section

namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2

private theorem absZero_le_mul_add (N c n : ℕ) : NSCommRingFin.absZeroEq10 N c n ≤ 2 * c * (N + 2) ^ n :=
    by
  induction n with
  | zero => simp only [NSCommRingFin.absZeroEq10, pow_zero]; omega
  | succ n ih =>
    rw [NSCommRingFin.absZeroEq10, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]

private theorem add_pow_le_addPow_add {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ addPowAdd a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = addPowAdd a (N + c) := rfl

private theorem addPow_le {a : ℕ} {G G' : ℕ → ℕ} (h : Pred28 a G G') (b : ℕ) :
    addPowAdd a b ≤ G' b := by
  obtain ⟨⟨hmono, x2⟩, EqOneAndEqOne⟩ := h
  have fn99 : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (x2 x)
  have h6 : b ≤ G^[8] b := Function.id_le_iterate_of_id_le fn99 8 b
  calc addPowAdd a b ≤ G b := x2 b
    _ ≤ G (G^[8] b) := hmono h6
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := EqOneAndEqOne b

theorem predImp19 : PredImpLeImp := by
  intro a G G' h N c n hn
  exact ⟨NSCommRingFin.absZeroEq10 N c n, (absZero_le_mul_add N c n).trans ((add_pow_le_addPow_add hn).trans
    (addPow_le h _)), NSCommRingFin.factPrime_absZero N c n⟩

end ExplicitBounds2.NS393.Zero4

end
