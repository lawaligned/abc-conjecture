import Arithmetic.Roth.Subspace.MaxMulAdd
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

theorem maxMul {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hS : LeImpFieldNumber3 A)
    (hP : FieldNumberFieldFin5 C) (f3 : FieldNumberFieldFin8) (hNe : FieldNumberFieldFin4) (f4 : FieldNumberFieldFin11) :
    Le3 (maxMulAdd A C) := by
  intro n q d t hn K _ _ hd L hgen x hx x2 x3
  obtain ⟨x4, hD0, _, hLr⟩ := f4 K n q L ∅
  have h6 : 1 ≤ oneAddListHeight2_2 L := by simp only [oneAddListHeight2_2]; linarith
  have h8 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have h9 : (0 : ℝ) ≤ C n q := Nat.cast_nonneg _
  have h10 : ((2 * (t + 1) * C n q + 1 : ℕ) : ℝ) ≤ maxMulAdd A C n q d t := by
    exact_mod_cast le_max_right _ _
  have haS : ((A n q d (2 * t + 1) : ℕ) : ℝ) ≤ maxMulAdd A C n q d t := by
      exact_mod_cast le_max_left _ _
  push_cast at h10
  have h11 : (1 : ℝ) ≤ maxMulAdd A C n q d t := by nlinarith
  have hpos : 0 ≤ (maxMulAdd A C n q d t : ℝ) * oneAddListHeight2_2 L := by positivity
  have hx0 : 0 ≤ affineHeight2 x := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have x5 := f3 K n q L x
  by_cases hq : q ≤ n
  · have h14 : (q : ℝ) ≤ n := by exact_mod_cast hq
    have : ((q : ℝ) - n - 1 / ((t     : ℝ) + 1)) * affineHeight2 x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg  (by linarith) hx0
    linarith
  push_neg at hq
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have h15 : listHeight2 L ≤ (maxMulAdd A C n q d t : ℝ) * oneAddListHeight2_2 L := by
    have : listHeight2 L ≤ oneAddListHeight2_2 L := by simp only [oneAddListHeight2_2]; linarith
    nlinarith
  have h16 : ∀ j, L j ⬝ᵥ x ≠ 0 := fun j =>
    x2 (L j) (hNe K n q L hn1 hq.le hgen j) ((hLr j).trans h15)
  obtain ⟨T, x6, x7, hfr, hineq⟩ := hP K n q L hn1 hq hgen x hx h16
  have h17 : (A n q d (2 * t + 1) : ℝ) * oneAddListHeight2_2 L ≤ (maxMulAdd A C n q d t : ℝ) * oneAddListHeight2_2 L :=
    mul_le_mul_of_nonneg_right haS (by linarith)
  have h18 : ∀ y : Fin n → K, y ≠ 0 → affineHeight2 y ≤ (A n q d (2 * t + 1) : ℝ) * oneAddListHeight2_2 L → y ⬝ᵥ x ≠ 0 :=
    fun y hy h => x2 y hy (h.trans h17)
  have h19 : (A n q d (2 * t + 1) : ℝ) * oneAddListHeight2_2 L < affineHeight2 x := lt_of_le_of_lt h17 x3
  have key := hS n q d (2 * t + 1) hn K hd L x hx h18 h19 T x6 x7 hfr
  have hcast : (((2 * t + 1 : ℕ) : ℝ) + 1) = 2 * ((t : ℝ) + 1) := by push_cast; ring
  rw [hcast] at key
  have h20 : (C n q : ℝ) * oneAddListHeight2_2 L * (2 * ((t : ℝ) + 1)) ≤ affineHeight2 x := by
    have : (2 * ((t : ℝ) + 1) * C n q + 1) * oneAddListHeight2_2 L ≤ (maxMulAdd A C n q d t : ℝ) * oneAddListHeight2_2 L :=
      mul_le_mul_of_nonneg_right h10 (by linarith)
    nlinarith
  have h22 : (C n q : ℝ) * oneAddListHeight2_2 L ≤ (1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1))) * affineHeight2 x := by
    have hdiff : 1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1)) = 1 / (2 * ((t : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact h20
  nlinarith

end ExplicitBounds2.SubspaceTheorem2
