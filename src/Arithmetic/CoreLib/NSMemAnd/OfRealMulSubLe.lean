module

public import Arithmetic.CoreLib.Closed.EqMapAddPullbackBot
public import Arithmetic.CoreLib.NSAddEqAdd.RelPowerOfPowEqRelWindowAdd

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLib.NSMemAnd
open Closed2 NSAddEqAdd2

variable {T : Closed2} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem rel_window_ne (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) : T.rel S (T.window φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (rel_powerOf_pow_ne ho hφ) (T.rel_le_rel3 S le_sup_right)

theorem rel_window_le_rel (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.window φ Z) ≤ T.rel X (T.window φ Y) + T.rel Y (T.window φ Z) := by
  refine (T.rel_le_rel_add_rel X (T.window φ Y) _).trans_eq (congrArg _ ?_)
  rw [window, sup_comm]
  exact T.rel_eq_rel6 le_sup_right Y

theorem rel_le_rel_add_rel_add_rel (B S S' X : T.Sub ι) : T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') := by
  rw [add_comm]
  exact (T.rel_le_rel_add_rel B (S ⊔ S') X).trans
    (add_le_add le_rfl (le_self_add.trans (T.rel_add_rel_le_rel_add_rel S S' X)))

private theorem rel_le_rel_add_rel4 (X Y Y' : T.Sub ι) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.rel_le_rel_add_rel X (X ⊓ Y') _).trans ?_
  rw [T.fintypeSubRelEqRel, add_comm]
  exact add_le_add (T.rel_le_rel2 X Y Y') le_rfl

private theorem rel_powerOf_pow_eq_ofReal_mul (h : T.MemAndLe S) (hφ : 0 ≤ φ) :
    T.rel S (T.powerOf φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.fn262 S) := by
  rw [← ofReal_eq_rel h.2.1 hφ, (eq_mul_of_memAnd_iff h.1 h.2.1).1 h φ hφ]

private theorem zero_le38 (S : T.Sub ι) : 0 ≤ T.fn262 S := ENNReal.toReal_nonneg

private theorem rel_powerOf_pow_add (h : T.MemAndLe S) (h' : T.MemAndLe S') (hB : T.MemAndLe B)
    (rk : T.fn262 B + T.fn262 (S ⊓ S') = T.fn262 S + T.fn262 S') (hφ : 0 ≤ φ) :
    T.rel B (T.powerOf φ (T.o.pow ι)) + T.rel (S ⊓ S') (T.powerOf φ (T.o.pow ι)) =
      T.rel S (T.powerOf φ (T.o.pow ι)) + T.rel S' (T.powerOf φ (T.o.pow ι)) := by
  have nonneg := fun X : T.Sub ι => mul_nonneg hφ (zero_le38 X)
  rw [rel_powerOf_pow_eq_ofReal_mul h hφ, rel_powerOf_pow_eq_ofReal_mul h' hφ, rel_powerOf_pow_eq_ofReal_mul hB hφ, rel_powerOf_pow_eq_ofReal_mul (h.aux41 h') hφ,
    ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, rk, mul_add]

private theorem rel_window_le_rel2 (h : T.MemAndLe S) (h' : T.MemAndLe S') (hB : T.MemAndLe B)
    (rk : T.fn262 B + T.fn262 (S ⊓ S') = T.fn262 S + T.fn262 S') (hφ : 0 ≤ φ) :
    T.rel (T.window φ S ⊓ T.window φ S') (T.window φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  have split := rel_powerOf_pow_eq_rel_window_add (S := T.window φ S ⊓ T.window φ S') (inf_le_inf le_sup_left le_sup_left) φ
  have modular := T.rel_add_rel_eq_rel_add_rel (A := T.window φ S) (B := T.window φ S') le_sup_right le_sup_right
  rw [sup_idem, inf_idem, split, window, window, T.rel_eq_rel8, T.rel_eq_rel8, ← sup_sup_distrib_right, T.rel_eq_rel8,
    ← rel_powerOf_pow_add h h' hB rk hφ, ← add_assoc,
    ENNReal.add_left_inj (rel_powerOf_pow_ne (h.aux41 h').2.1 hφ)] at modular
  have triangle := T.rel_le_rel_add_rel B (S ⊔ S') (T.powerOf φ (T.o.pow ι))
  rw [modular, add_comm] at triangle
  exact (ENNReal.add_le_add_iff_right (rel_powerOf_pow_ne (sup_le h.2.1 h'.2.1) hφ)).1 triangle

theorem rel_window_le_rel_window_add_rel (h : T.MemAndLe S) (h' : T.MemAndLe S') (hB : T.MemAndLe B)
    (rk : T.fn262 B + T.fn262 (S ⊓ S') = T.fn262 S + T.fn262 S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.window φ (S ⊓ S')) ≤ T.rel X (T.window φ S) + T.rel X (T.window φ S') + T.rel B (S ⊔ S') :=
  (T.rel_le_rel_add_rel X (T.window φ S ⊓ T.window φ S') _).trans
    (add_le_add (rel_le_rel_add_rel4 X _ _) (rel_window_le_rel2 h h' hB rk hφ))

theorem ofReal_mul_sub_le (h' : T.MemAndLe S') (hB : T.MemAndLe B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.fn262 B - T.fn262 S')) ≤ T.rel S (T.window φ S') + T.rel B (S ⊔ S') := by
  have split := rel_powerOf_pow_eq_rel_window_add le φ
  rw [rel_powerOf_pow_eq_ofReal_mul hB hφ, rel_powerOf_pow_eq_ofReal_mul h' hφ] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (zero_le38 S')), split,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (T.window φ S') = 0 := T.rel2 le_sup_left
  simpa only [zero, add_zero] using rel_le_rel_add_rel_add_rel B S S' (T.window φ S')

end CoreLib.NSMemAnd
