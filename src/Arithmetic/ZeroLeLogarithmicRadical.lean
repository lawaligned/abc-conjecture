import Arithmetic.NSFactPrimeField.FinPowAddOneNamespace

section

noncomputable section
namespace Arithmetic2
open NSFactPrimeField

def PowLeAnd (P1 : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ P1 k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → IntCriterion (ι × Fin d) (κ × Fin d) Unit n s (P1 k) J₀ Q →
    FieldCriterion d ι κ n s k J₀ ((Q + 1) * P1 k)

theorem card_finPow_le_mulPow {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (FinPowAddOneNamespace r) ≤ mulPowMulAddOne d r s l m κ ∧ 7 ≤ mulPowMulAddOne d r s l m κ ∧ d + 1 ≤ mulPowMulAddOne d r s l m κ ∧ m + 1 ≤ mulPowMulAddOne d r s l m κ := by
  have h1 : m + 1 ≤ mulAddOne4 m * (l + s + 1) + RenamingGroup d κ (d + 1) := by
    have : m + 1 ≤ mulAddOne4 m := by unfold mulAddOne4; nlinarith
    nlinarith [Nat.zero_le (RenamingGroup d κ (d + 1)), Nat.zero_le (mulAddOne4 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (FinPowAddOneNamespace r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = mulAddOne4 m * (l + s + 1) + RenamingGroup d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [mulPowMulAddOne, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have h6 : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h8 : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h9 : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem le_mulAdd4 (d t : ℕ) : 2 ≤ mulAddMulPowAdd d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold mulAddMulPowAdd
  nlinarith

theorem zero_le_logarithmicRadical {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement2.logarithmicRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem pred_zero (ε A : ℝ) : AbcStatement2.Pred7 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

end Arithmetic2
