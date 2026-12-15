import Arithmetic.ExplicitBounds.SubspaceTheorem.NeZeroLogPlus

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2

theorem absZero_add_one_eq_mul_absZero_add (N q d t u j : ℕ) :
    absZeroEq13 N q d t u (j + 1) = 4 * (absZeroEq12 N q d t u (j + 1) + addMulMulAddDef N q d t) + 2 + mulAddOneMulKappa11 N q d t u := rfl

theorem absZero_add_eq_absZero_add_one_add (N q d t u j : ℕ) :
    absZeroEq12 N q d t u (j + 2) = absZeroEq12 N q d t u (j + 1) + addMulMulAddDef N q d t + (d - 1) * absZeroEq13 N q d t u
            (j + 1) := rfl

theorem mulAdd_eq_mul_add_one_mul_mulMul (N q d t u : ℕ) (hd : 1 ≤ d) :
    (mulAddOneMulKappa11 N q d t u : ℝ) = 2 * N * ((u : ℝ) + 1) * ((d : ℝ) * (mulMulAddAdd N q d t * ((2 * kappa11 N q d t +
      1 / (2 * field25 N q d t)) * field25 N q d t + 2 * kappa11 N q d t) + addMulMulAddDef N q d t * N)) := by
  have he : 0 < field25 N q d t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have h9 : (field25 N q d t : ℝ) ≠ 0 := by positivity
  simp only [mulAddOneMulKappa11]; push_cast; field_simp; ring

theorem absZero_add_one_eq_mul_mulMul_mul (N q d t u j : ℕ) (h' : ℝ) :
    absZeroEq24 N q d t u h' (j + 1) = (d : ℝ) * (mulMulAddAdd N q d t * ((2 * kappa11 N q d t + 1 / (2 * field25 N q d t)) *
      field25 N q d t + 2 * kappa11 N q d t) + addMulMulAddDef N q d t * N) + (1 + 1 / (4 * d)) * h' * absZeroEq12 N q d t u
          (j + 2) :=
  rfl

theorem zero_le_mul_add_one_div_mul (d T A e κ N : ℕ) :
    (0 : ℝ) ≤ (d : ℝ) * (T * ((2 * A + 1 / (2 * e)) * e + 2 * A) + κ * N) := by
  positivity

theorem add_one_mul_le (N q d t u : ℕ) : (u + 1) * N ≤ addMulAddAddMulAddAdd N q d t u := by
  unfold addMulAddAddMulAddAdd
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 8))
  rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem add_one_add_one_div_mul_add {d N u h' X γ E κ G K : ℝ} (hd : 1 ≤ d) (h9 : 0 ≤ γ) (h10 : 0 ≤ E + κ)
    (hG : G = 4 * (E + κ) + 2 + 2 * N * (u + 1) * γ) (h6 : 1 ≤ N * (u + 1) * h') (h8 : 1 / K ≤ h')
    (oneAddListHeight2_2 : 0 < h') (hX : (d - 1 / 4) * h' ≤ X) :
    γ + (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) + 1 / K ≤ G * X := by
  have h11 : 0 ≤ G := by rw [hG]; nlinarith
  have hw : (1 + 1 / (4 * d)) * (d - 1) = d - 1 / 4 - 1 / 2 - 1 / (4 * d) := by
    field_simp; ring
  have hc : 1 + 1 / (4 * d) ≤ 2 := by
    have : 1 / (4 * d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e1 : (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) =
      (1 + 1 / (4 * d)) * (h' * (E + κ)) + (d - 1 / 4 - 1 / 2 - 1 / (4 * d)) * (h' * G) := by
    rw [← hw]; ring
  have e2 : h' * G = 4 * (h' * (E + κ)) + 2 * h' + 2 * (N * (u + 1) * h') * γ := by rw [hG]; ring
  have h14 : γ ≤ (N * (u + 1) * h') * γ := le_mul_of_one_le_left h9 h6
  have h15 : (1 + 1 / (4 * d)) * (h' * (E + κ)) ≤ 2 * (h' * (E + κ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have h16 : 0 ≤ 1 / (4 * d) * (h' * G) := by
    have : 0 ≤ h' * G := by positivity
    positivity
  have h17 : G * ((d - 1 / 4) * h') ≤ G * X := mul_le_mul_of_nonneg_left hX h11
  rw [e1]
  nlinarith [e2, h14, h15, h16, h17, h8]

theorem leImp4 : LeImpOneLeImp := by
  intro N q d t u h' x J hN hd tendstoAtTop hh _ hx j hj1 _
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have oneAddListHeight2_2 : 0 < h' := by nlinarith
  have h6 : 1 ≤ (N : ℝ) * ((u : ℝ) + 1) * h' := by nlinarith
  have hK : ((u : ℝ) + 1) * N ≤ addMulAddAddMulAddAdd N q d t u := by exact_mod_cast add_one_mul_le N q d t u
  have h9 : (0 : ℝ) < addMulAddAddMulAddAdd N q d t u := by nlinarith
  have h8 : 1 / (addMulAddAddMulAddAdd N q d t u : ℝ) ≤ h' := by
    rw [div_le_iff₀ h9]; nlinarith [mul_le_mul_of_nonneg_left hK oneAddListHeight2_2.le]
  have hxJ : ((d : ℝ) - 1 / 4) * h' ≤ x / J := by rw [le_div_iff₀ tendstoAtTop]; exact hx
  have h10 : (absZeroEq12 N q d t u (j + 2) : ℝ) =
      absZeroEq12 N q d t u (j + 1) + addMulMulAddDef N q d t + ((d : ℝ) - 1) * absZeroEq13 N q d t u (j + 1) := by
    rw [absZero_add_eq_absZero_add_one_add]; push_cast [Nat.cast_sub hd]; ring
  have h11 : (absZeroEq13 N q d t u (j + 1) : ℝ) =
      4 * ((absZeroEq12 N q d t u (j + 1) : ℝ) + addMulMulAddDef N q d t) + 2 + mulAddOneMulKappa11 N q d t u := by
    rw [absZero_add_one_eq_mul_absZero_add]; push_cast; ring
  rw [mulAdd_eq_mul_add_one_mul_mulMul N q d t u hd] at h11
  refine ⟨?_, ?_⟩
  · rw [absZero_add_one_eq_mul_mulMul_mul]
    exact add_nonneg (zero_le_mul_add_one_div_mul _ _ _ _ _ _)
        (mul_nonneg (mul_nonneg (by positivity) oneAddListHeight2_2.le) (Nat.cast_nonneg _))
  · rw [absZero_add_one_eq_mul_mulMul_mul, h10]
    exact add_one_add_one_div_mul_add hd' (zero_le_mul_add_one_div_mul _ _ _ _ _ _)
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (h11.trans (by ring)) h6 h8 oneAddListHeight2_2 hxJ

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
