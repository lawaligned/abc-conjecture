import Arithmetic.Criterion

namespace ExplicitBounds2.NSAux11
open Arithmetic2

theorem le_sub_one_div_mul {a τ t e R J : ℝ} (tendstoAtTop : 0 ≤ J) (ha : a ≤ τ * J)
    (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J :=
  ha.trans (mul_le_mul_of_nonneg_right (by linarith) tendstoAtTop)

theorem le_sub_one_div {a t R J : ℝ} (ht : t = 1) (tendstoAtTop : 0 ≤ J) (ha : a ≤ J / 4)
    (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 tendstoAtTop]

theorem mul_le_sub_one {a t R J : ℝ} (ht : t = 1) (tendstoAtTop : 0 ≤ J)
    (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 tendstoAtTop]

theorem mul_logPlus_zero_le {Q J : ℝ} (tendstoAtTop : 0 ≤ J) : Q * Arithmetic2.logPlus 0 ≤ J := by
  rwa [show Arithmetic2.logPlus 0 = 0 by simp [Arithmetic2.logPlus], mul_zero]

theorem mul_le4 {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R)
    (he : e ≤ 1 / 12) (hR : 0 < R) (tendstoAtTop : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (ha.trans h1) hQ]

theorem mul_le8 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L)
    (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (tendstoAtTop : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h6 : 0 < R := by linarith
  have h8 : 0 ≤ J := by nlinarith
  have h9 : 0 < Q' := by nlinarith
  have h1 : Q * (J / Q') ≤ J / R := by
    rw [mul_div_assoc', div_le_div_iff₀ h9 h6]
    nlinarith [mul_le_mul_of_nonneg_left hQ' h8]
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h8 (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hQ, mul_le_mul_of_nonneg_left ha hQ]

theorem logPlus_le_add_one (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    Arithmetic2.logPlus (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have h6 : (a : ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ ((B : ℝ) + 2) * (k + 1) := by
    nlinarith [(B.cast_nonneg : (0 : ℝ) ≤ B), (k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B : ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg a.cast_nonneg]
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h2 : Arithmetic2.logPlus (a : ℤ) ≤ Real.log (((B : ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (one_pos.trans_le (le_max_left _ _)) hmax
  nlinarith [Real.log_nonneg h1, (k.cast_nonneg : (0 : ℝ) ≤ k)]

end ExplicitBounds2.NSAux11
