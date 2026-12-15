import Arithmetic.ExplicitBounds.CurveHeights.FieldNumberFieldLe
import Arithmetic.ExplicitBounds.CurveHeights.BindDegreeOfLe
import Arithmetic.ExplicitBounds.CurveHeights.CovecOne
import Arithmetic.ExplicitBounds.CurveHeights.IrreducibleLiftAlgebraicClosureOne
import Arithmetic.ExplicitBounds.CurveHeights.TotalDegreeAddMulLt
import Arithmetic.ExplicitBounds.CurveHeights.EqSumMemSupport
import Arithmetic.ExplicitBounds.CurveHeights.LiftEq
import Arithmetic.ExplicitBounds.Curves.LogMaxOnePow

noncomputable section
namespace ExplicitBounds2.CurveHeights2
open Arithmetic2
open D

section NSAbsFinEq
variable {F : Type} [Field F] [NumberField F]

private theorem zero_le12 (x : F) : 0 ≤ AbcStatement2.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem one_eq_zero2 : AbcStatement2.ht (1 : F) = 0 := by
  rw [AbcStatement2.ht, Height.logHeight₁_one, zero_div]

private theorem le129 (n : ℕ) : AbcStatement2.ht (n : F) ≤ n := by
  have h := Curves.add_le_add_mul (0 : F) n
  have h0 : AbcStatement2.ht (0 : F) = 0 := by rw [AbcStatement2.ht, Height.logHeight₁_zero, zero_div]
  rw [zero_add, h0, zero_add] at h
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem mvPolynomial_le {σ : Type} (c : F) : hP3 (MvPolynomial.C c : MvPolynomial σ F) ≤
    AbcStatement2.ht c := by
  classical
  unfold hP3
  by_cases hc : c = 0
  · subst hc
    simp [zero_le12]
  · simp [MvPolynomial.support_C, hc]

private theorem zero_le53 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ hP3 P :=
  Finset.sum_nonneg fun _ _ => zero_le12 _

end NSAbsFinEq

theorem fieldNumber_eq_gt_mul : FieldNumberFieldLe3 (fun N => 100 * (N + 1) ^ 6) := by
  intro N F _ _ hN G hS
  have h6 : G ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hS.2 (fun _ => 1) fun h => one_ne_zero (congrFun h 0)
    simp at hi
  obtain ⟨u, v, hu, fn94, hc⟩ := NSAevalOneEval.le_and_eval_ne hS.1 h6
  obtain ⟨j, hj, hR⟩ := NSAevalOneEval.totalDegree_add_mul_lt hN hS hc
  have hH := NSAevalOneEval.sumMem_one_le_mul (F := F) hS.1 hu fn94
  have hA := zero_le53 G
  set A := hP3 G with x2
  set Q : ℝ := ((N : ℝ) + 1) ^ 6 with h8
  have h9 : (1 : ℝ) ≤ Q := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h10 : ((N : ℝ) + 1) ^ 2 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have h11 : ((N : ℝ) + 1) ^ 3 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have h14 : 0 ≤ Q * A := mul_nonneg (by linarith) hA
  refine ⟨NSAevalOneEval.one3 G u v, 1, j, MvPolynomial.C ((j : F) ^ 2),
    ⟨le_rfl, by omega, NSAevalOneEval.covec_one hS.1 hc, MvPolynomial.isHomogeneous_C _ _,
      NSAevalOneEval.irreducible_lift_algebraicClosure_one hS hc, hR⟩, ?_, ?_⟩
  · have hj1 : (j : ℝ) ≤ 2 * Q := by
      have : j ≤ 2 * (N + 1) ^ 6 :=
        hj.trans (Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (Nat.le_succ N) 3).trans
          (Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num))))
      rw [h8]
      exact_mod_cast this
    have hj2 : ((j ^ 2 : ℕ) : ℝ) ≤ 4 * Q := by
      have : j ^ 2 ≤ 4 * (N + 1) ^ 6 := by
        calc j ^ 2 ≤ (2 * N ^ 3) ^ 2 := Nat.pow_le_pow_left hj 2
          _ = 4 * N ^ 6 := by ring
          _ ≤ 4 * (N + 1) ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_succ N) 6)
      rw [h8]
      exact_mod_cast this
    have h3 := le129 (F := F) j
    have h4 : hP3 (MvPolynomial.C ((j : F) ^ 2) : mvPolynomialFinSection F) ≤ ((j ^ 2 : ℕ) : ℝ) := by
      refine (mvPolynomial_le _).trans ?_
      have := le129 (F := F) (j ^ 2)
      rwa [Nat.cast_pow] at this
    rw [one_eq_zero2]
    push_cast
    nlinarith
  · intro P _ hPG i k hi
    push_cast
    rcases NSAevalOneEval.div_le_mul_sumMem hS.1 hu fn94 hc hPG hi with h | ⟨s, t, hst, h⟩
    · left
      nlinarith
    · right
      refine ⟨s, t, hst, ?_⟩
      have hT := zero_le12 t
      have h5 : 3 * ((N : ℝ) + 1) ^ 3 * (1 + AbcStatement2.ht t) ≤ 3 * Q * (1 + AbcStatement2.ht t) := by
        gcongr
      have h15 : 0 ≤ Q * AbcStatement2.ht t := mul_nonneg (by linarith) hT
      nlinarith

end ExplicitBounds2.CurveHeights2
