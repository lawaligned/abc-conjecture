import Arithmetic.ExplicitBounds.CurveHeights.FieldNumberFieldLe
import Arithmetic.ExplicitBounds.CurveHeights.IrreduciblePowSubMapAlgebraMap
import Arithmetic.ExplicitBounds.CurveHeights.TotalDegreeEqZero2
import Arithmetic.ExplicitBounds.Curves.LogMaxOnePow

namespace ExplicitBounds2.CurveHeights2
open Arithmetic2
open D Polynomial

private theorem eval_ne_zero {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : f ≠ 0) :
    ∃ j ≤ f.natDegree, f.eval (j : F) ≠ 0 := by
  by_contra! H
  apply hf
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (ι := Fin (f.natDegree + 1))
    (f := fun i => ((i : ℕ) : F)) (fun i k hik => Fin.ext (Nat.cast_injective hik))
    (fun i => H i (Nat.lt_succ_iff.mp i.2)) ?_
  simp

theorem fieldNumber_eq_gt_add : FieldNumberFieldLeImpLe (fun _ m => m + 2) := by
  intro N m a F _ _ hN ha hm f hf hfm
  have h6 : f ≠ 0 := hf.ne_zero
  have h8 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at ha
    · exact h
  have hN1 : 1 ≤ N := by omega
  have haN : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h9 : f.natDegree = a * N ∨ f.natDegree + 1 = a * N := by rw [hfm]; exact hm
  have hle : f.natDegree ≤ a * N := by omega
  obtain ⟨j, hj, h10⟩ := eval_ne_zero h6
  refine ⟨powSubTheorem f (a * N) N, 1, (j : F), 0, ⟨h8, hN, covec_powSub_mul f hN1,
    MvPolynomial.isHomogeneous_zero _ _ _, irreducible_powSub_map_algebraMap hf hN1 h9 haN,
        fun h h1 h2 => ?_⟩,
    ?_, fun s t hst => ?_⟩
  · rw [totalDegree_eq_zero2 hf hN1 h9 h10 h1 h2, zero_add]
    have h3 : 3 * N ≤ a * (N - 1) * N := Nat.mul_le_mul_right N ha
    have h4 : a * N * (N - 1) = a * (N - 1) * N := by ring
    omega
  · have hG := sumMem_powSub_le (N := N) hle hN1
    have hU : 0 ≤ hU2 f := Finset.sum_nonneg fun _ _ =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have h1 : AbcStatement2.ht (1 : F) = 0 := by simp [AbcStatement2.ht, Height.logHeight₁_one]
    have h0 : hP3 (0 : mvPolynomialFinSection F) = 0 := by simp [hP3]
    have hj' : AbcStatement2.ht (j : F) ≤ m := by
      have h := Curves.add_le_add_mul (0 : F) j
      rw [zero_add, show AbcStatement2.ht (0 : F) = 0 by
          simp [AbcStatement2.ht, Height.logHeight₁_zero], zero_add] at h
      have hl : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast hfm ▸ hj
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    push_cast
    rw [h1, h0]
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hU]
  · rw [powSub_eval₂_eval_one hle, hst, sub_self]

end ExplicitBounds2.CurveHeights2
