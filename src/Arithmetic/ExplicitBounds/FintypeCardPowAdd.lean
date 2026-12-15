import Arithmetic.Assembly.Main
import Arithmetic.E.LeImpThreshold.Lemmas
import Arithmetic.Core.FintypeCardLe

namespace ExplicitBounds2
open Arithmetic2 Arithmetic2.E

def powAddPow (k : ℕ) : ℕ := 2 ^ (k + 2) ^ 80

theorem criterionBound_liftBound_le_powAdd {s n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    Assembly.criterionBound Assembly.liftBound k s n k ≤ powAddPow k := by
  have eqGt23 : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have prod : k + 2 ≤ (k + 2) * n := Nat.le_mul_of_pos_right _ hn
  refine (Assembly.criterionBound_liftBound_le_pow_mul_pow_mul (P := k + 2) (by omega) (by omega) (by omega) hn
    (le_trans (by omega) Nat.lt_two_pow_self.le) (le_trans (by omega) Nat.lt_two_pow_self.le)).trans
    (Nat.pow_le_pow_right two_pos ?_)
  have h₁ : n ≤ k + 2 := by omega
  have h₂ : 2 ^ 85 ≤ (k + 2) ^ 70 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 3 ≤ k + 2 by omega) 70)
  generalize k + 2 = x at h₁ h₂
  exact (Nat.mul_le_mul h₂ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2))
      h₁)).trans_eq (by ring)

theorem fintypeCard_powAdd : FintypeCardLe2 powAddPow :=
  fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  (Assembly.intCriterion_holds' ι κ φ n s k k hι hκ hφ (hn.trans_le hnk) le_rfl hn hnk hs).mono
    (criterionBound_liftBound_le_powAdd hn hnk hs) (criterionBound_liftBound_le_powAdd hn hnk hs)

theorem fintypeCard4 : NS456.Core.FintypeCardLe3 := fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  ⟨_, _, fintypeCard_powAdd ι κ φ n s k hι hκ hφ hn hnk hs⟩

theorem monotone_powAdd : Monotone powAddPow := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

theorem primrec_powAdd : Primrec powAddPow :=
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  pow.comp (.const 2) (pow.comp (Primrec.nat_add.comp .id (.const 2)) (.const 80))

theorem pred_add_one_powAdd {h y k : ℕ} (hy : 20 ≤ y) (hk : LeImpThreshold.Pred2 h y 0 k) :
    LeImpThreshold.Pred2 (h + 1) y 130 (powAddPow k) :=
  ((hk.add (LeImpThreshold.pred_zero2 hy 2)).pow 80).exp.mono (by decide)

theorem pred_add_powAdd {h y k : ℕ} (hy : 20 ≤ y) (hk : LeImpThreshold.Pred2 h y 0 k) :
    LeImpThreshold.Pred2 (h + 6) y 130 (powAddPow k) :=
  (pred_add_one_powAdd hy hk).up.up.up.up.up

end ExplicitBounds2
