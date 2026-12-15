import Arithmetic.ExplicitBounds.NSAevalEqAeval.AddOneAbbrev

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval


private theorem lt_renamingGroup_add_one {d : ℕ} (κ : ℕ) (hd : 1 ≤ d) : κ < Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1) :=
  Nat.lt_of_lt_of_le κ.lt_succ_self (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

private theorem mulPow_eq_mul_pow_mul_mulAdd_mul (d r s l m κ : ℕ) :
    Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ =
      d * (100 * (r ^ 4 * (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s + 1))) + 100 * (r ^ 4 * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d +
          1))) := by
  rw [Arithmetic2.NSFactPrimeField.mulPowMulAddOne]; ring

private theorem mulPow_le_mul_pow_mul_mulAdd_mul (r s l m : ℕ) :
    mulPowMulMulAddMul r s l m ≤ 36 * (r ^ 4 * (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s + 1))) :=
  calc mulPowMulMulAddMul r s l m = 36 * (r ^ 4 * (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s))) :=
      by rw [mulPowMulMulAddMul]; ring
    _ ≤ 36 * (r ^ 4 * (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s + 1))) := by gcongr 36 * (_ * (_ * ?_)); omega

theorem pow_lt_mulPow_and (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    r ^ 2 < Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ ∧ κ < Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ ∧ mulPowMulMulAddMul r s l m ≤
        Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m κ := by
  have hG := lt_renamingGroup_add_one κ hd
  have h6 : r ^ 2 ≤ r ^ 4 * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1) :=
    (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hκ : κ < r ^ 4 * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1) :=
    hG.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hA := mulPow_eq_mul_pow_mul_mulAdd_mul d r s l m κ ▸ Nat.le_mul_of_pos_left
    (100 * (r ^ 4 * (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s + 1))) + 100 * (r ^ 4 * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1)))
        hd
  have hK := mulPow_le_mul_pow_mul_mulAdd_mul r s l m
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem mul_mulPow_add_mul (d r s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : δ ≤ κ) :
    d * (mulPowMulMulAddMul r s l m + 2 * mulAddMulSub r s l m + (r + 1) * δ) ≤ Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m
        κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hF : mulAddMulSub r s l m ≤ r ^ 4 * (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s + 1)) :=
    calc mulAddMulSub r s l m ≤ Arithmetic2.NSFactPrimeField.mulAddOne4 m * (r * (l + s + 1)) := by
          rw [mulAddMulSub]; gcongr
          exact (Nat.sub_le _ _).trans (by gcongr <;> omega)
      _ = r * (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s + 1)) := by ring
      _ ≤ r ^ 4 * (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s + 1)) := by gcongr
  have h6 : (r + 1) * δ ≤ 2 * (r ^ 4 * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1)) :=
    calc (r + 1) * δ ≤ (2 * r ^ 4) * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1) :=
          Nat.mul_le_mul (by omega) (hδ.trans (lt_renamingGroup_add_one κ hd).le)
      _ = 2 * (r ^ 4 * Arithmetic2.NSFactPrimeField.RenamingGroup d κ (d + 1)) := by ring
  have hK := mulPow_le_mul_pow_mul_mulAdd_mul r s l m
  rw [mulPow_eq_mul_pow_mul_mulAdd_mul, show ∀ x y : ℕ, d * (100 * x + 100 * y) = 2 * (d * (50 * x + 50 * y)) by
    intros; ring, Nat.mul_div_cancel_left _ two_pos]
  exact Nat.mul_le_mul_left _ (by omega)

theorem mul_mulPow_add_mulAdd (d r s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (mulPowMulMulAddMul r s l m + Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l - (2 * s + 1))) ≤ Arithmetic2.NSFactPrimeField.mulPowMulAddOne d r s l m
        κ := by
  have hT : Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l - (2 * s + 1)) ≤ r ^ 4 * (Arithmetic2.NSFactPrimeField.mulAddOne4 m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hK := mulPow_le_mul_pow_mul_mulAdd_mul r s l m
  rw [mulPow_eq_mul_pow_mul_mulAdd_mul]
  exact Nat.mul_le_mul_left _ (by omega)

end ExplicitBounds2.NSAevalEqAeval
