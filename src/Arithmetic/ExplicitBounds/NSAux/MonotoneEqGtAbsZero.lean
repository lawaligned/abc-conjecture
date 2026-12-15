import Arithmetic.ExplicitBounds.NSAux.EqInlSub

section

namespace ExplicitBounds2.NSAux11

private theorem absZero_le_absZero {l M M' : ℕ} (hM : M ≤ M') :
    Arithmetic2.ConstantTuple.absZeroEq2 l M ≤ Arithmetic2.ConstantTuple.absZeroEq2 l M' := by
  induction l generalizing M M' with
  | zero => exact le_rfl
  | succ l ih => exact add_le_add (by omega) (ih (by gcongr))

private theorem monotone_eq_gt_absZero (M : ℕ) : Monotone fun l => Arithmetic2.ConstantTuple.absZeroEq2 l M :=
  monotone_nat_of_le_succ fun l =>
    (absZero_le_absZero (by nlinarith)).trans (Nat.le_add_left _ (2 * M))

theorem absZero_le_absZero2 {l l' M M' : ℕ} (hl : l ≤ l') (hM : M ≤ M') :
    Arithmetic2.ConstantTuple.absZeroEq2 l M ≤ Arithmetic2.ConstantTuple.absZeroEq2 l' M' :=
  (absZero_le_absZero hM).trans (monotone_eq_gt_absZero M' hl)

theorem absZero_le_mul_add_pow (l M : ℕ) : Arithmetic2.ConstantTuple.absZeroEq2 l M ≤ (8 * M + 8) ^ (3 ^ l) := by
  induction l generalizing M with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have hk : 3 ^ l ≠ 0 := by positivity
    calc Arithmetic2.ConstantTuple.absZeroEq2 (l + 1) M = 2 * M + Arithmetic2.ConstantTuple.absZeroEq2 l (8 * (2 * M + 1) ^ 2) := rfl
      _ ≤ (2 * M) ^ 3 ^ l + (8 * (8 * (2 * M + 1) ^ 2) + 8) ^ 3 ^ l :=
        add_le_add (Nat.le_self_pow hk _) (ih _)
      _ ≤ (2 * M + (8 * (8 * (2 * M + 1) ^ 2) + 8)) ^ 3 ^ l :=
        pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hk
      _ ≤ ((8 * M + 8) ^ 3) ^ 3 ^ l := by gcongr; nlinarith
      _ = (8 * M + 8) ^ 3 ^ (l + 1) := by rw [pow_succ' 3 l, pow_mul]

end ExplicitBounds2.NSAux11
