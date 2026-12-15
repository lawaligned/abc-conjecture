import Mathlib.Computability.Partrec
import Arithmetic.CountingFields.TorsionBound
import Arithmetic.ExplicitBounds.CountingFieldsBounds.AtMost
import Mathlib.Order.CompletePartialOrder

section

namespace ExplicitBounds2.CountingFieldsBounds2.NSZeroLtImp
open CountingFields2 _root_.NumberField Module

theorem primrec₂_eq_gt_pow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_addOne {C : ℕ → ℕ} (h : Computable C) : Computable (addOne3 C) :=
  h.comp (primrec₂_eq_gt_pow.comp Primrec.succ (Primrec.const 3)).to_comp

theorem computable_torsionBound {C : ℕ → ℕ} (h : Computable C) : Computable (torsionBound C) :=
  Primrec.nat_mul.to_comp.comp
    (primrec₂_eq_gt_pow.comp Primrec.succ (Primrec.nat_add.comp Primrec.id (Primrec.const 3))).to_comp
    (h.comp (primrec₂_eq_gt_pow.comp Primrec.id (Primrec.const 2)).to_comp)

theorem le_and_le_and (d l : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ g : ℕ, d ≤ g ∧ l ≤ g ∧
    (1 / (g + 1) : ℝ) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨d + l + n, by omega, by omega,
      le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) l]

theorem mul_pow_le_mul3 (C : ℕ) {x s t : ℝ} (hx : 1 ≤ x) (h : s ≤ t) : C * x ^ s ≤ C * x ^ t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx h) (Nat.cast_nonneg C)

theorem gtZero10 {C : ℕ → ℕ} (h : UnramifiedOutsideWith2 C) : GtZeroExists2 :=
  fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := le_and_le_and d 0 hε
  exact ⟨C g, fun m hm => CountingFieldsBounds2.NSZeroLtImp.atMost2_2 (h g d hd m hm) subset_rfl
      (mul_pow_le_mul3 _ (by exact_mod_cast hm) hg)⟩

theorem gtZero8 {C : ℕ → ℕ} (h : DiscriminantMultiplicityWith2 C) :
    GtZeroExists3 := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := le_and_le_and d 0 hε
  exact ⟨C g, fun D hD => CountingFieldsBounds2.NSZeroLtImp.atMost2_2 (h g d hd D hD) subset_rfl
      (mul_pow_le_mul3 _ (by exact_mod_cast hD) hg)⟩

theorem gtZero9 {C : ℕ → ℕ} (h : NearlyLinearWith2 C) : GtZeroExistsOneLe := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := le_and_le_and d 0 hε
  exact ⟨C g,
      fun X hX => CountingFieldsBounds2.NSZeroLtImp.atMost2_2 (h g d hd X hX) subset_rfl
          (mul_pow_le_mul3 _ hX (by linarith))⟩

theorem zeroLt22 {C : ℕ → ℕ} (h : MalleUpperWith2 C) : ZeroLtImp3 := fun d a ha _ hε => by
  obtain ⟨g, hd, -, hg⟩ := le_and_le_and d 0 hε
  exact ⟨C g, fun X hX => CountingFieldsBounds2.NSZeroLtImp.atMost2_2 (h g d a hd ha X hX) subset_rfl
      (mul_pow_le_mul3 _ hX (by linarith))⟩

theorem zeroLt17 {C : ℕ → ℕ} (h : ClassGroupTorsionWith2 C) : ZeroLtImpGtZero :=
  fun d l hl _ hε => by
  obtain ⟨g, hd, hlg, hg⟩ := le_and_le_and d l hε
  refine ⟨C g, fun K _ _ hK => (h g l hl hlg K (hK.le.trans hd)).trans (mul_pow_le_mul3 _ ?_ hg)⟩
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end ExplicitBounds2.CountingFieldsBounds2.NSZeroLtImp
