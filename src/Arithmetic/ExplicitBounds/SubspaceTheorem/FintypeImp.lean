import Arithmetic.ExplicitBounds.SubspaceTheorem.AddOneLeSupLe
section

namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
theorem mul_sum_sub_one {N r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) {l s₃ dimOf : ℝ}
    (hl : 0 ≤ l) (hs : 0 ≤ s₃) (hlg : 0 ≤ dimOf) :
    l * (((∑ i, a i : ℕ) : ℝ) - 1) * dimOf - (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a i : ℕ) : ℝ) *
        dimOf) ≤
      max 0 (l * (((∑ i, divSupLeDef r a i : ℕ) : ℝ) - 1) - s₃) * (supLePow r a : ℝ) * dimOf := by
  obtain ⟨-, x2, -, h8⟩ := finImp10 N r a hr
  have h6 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h9 : (0 : ℝ) ≤ supLePow r a := Nat.cast_nonneg _
  have hR : 0 ≤ max 0 (l * (((∑ i, divSupLeDef r a i : ℕ) : ℝ) - 1) - s₃) * (supLePow r a : ℝ) * dimOf :=
    mul_nonneg (mul_nonneg (le_max_left _ _) h9) hlg
  rcases Nat.eq_zero_or_pos (∑ i, a i) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have e0 : l * (0 - 1) * dimOf - (l * ((N : ℝ) + 1) / r + s₃) * (0 * dimOf) = -(l * dimOf) := by ring
    rw [e0]
    linarith [mul_nonneg hl hlg]
  · have h10 : (supLePow r a : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast h8 hpos
    set A : ℝ := ((∑ i, a i : ℕ) : ℝ)
    set E : ℝ := ((∑ i, divSupLeDef r a i : ℕ) : ℝ)
    set k : ℝ := (supLePow r a : ℝ)
    have h1 : (l * (E - 1) - s₃) * k * dimOf ≤ max 0 (l * (E - 1) - s₃) * k * dimOf :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) h9) hlg
    have h2 : l * (A - 1 - ((N : ℝ) + 1) * A / r) * dimOf ≤ l * (k * (E - 1)) * dimOf :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x2 hl) hlg
    have h3 : s₃ * k * dimOf ≤ s₃ * A * dimOf :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10 hs) hlg
    have e1 : (l * (E - 1) - s₃) * k * dimOf = l * (k * (E - 1)) * dimOf - s₃ * k * dimOf := by ring
    have e2 : l * (A - 1) * dimOf - (l * ((N : ℝ) + 1) / r + s₃) * (A * dimOf) =
        l * (A - 1 - ((N : ℝ) + 1) * A / r) * dimOf - s₃ * A * dimOf := by ring
    rw [e2]
    linarith

theorem fintypeImp23 : FintypeImpFinImpDimOf := by
  intro N d r l s₃ Δ J ι _ a dimOf hr hl hs hΔ tendstoAtTop hlg x2 hS
  have h6 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : 0 ≤ l * ((N : ℝ) + 1) / r + s₃ := by positivity
  have hsum := Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) =>
    mul_sum_sub_one hr (a P) hl hs (hlg P)
  have e : ∑ P, (l * (((∑ i, a P i : ℕ) : ℝ) - 1) * dimOf P -
        (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a P i : ℕ) : ℝ) * dimOf P)) =
      l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * dimOf P -
        (l * ((N : ℝ) + 1) / r + s₃) * ∑ P, ((∑ i, a P i : ℕ) : ℝ) * dimOf P := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun P _ => by ring
  rw [e] at hsum
  have x3 := mul_le_mul_of_nonneg_left hS hc
  have h8 : ((N : ℝ) + 1) * (6 * N) / r ≤ Δ / 4 := by
    rw [div_le_iff₀ h6]
    nlinarith
  have h9 : 0 ≤ l * d * J := by positivity
  have h4 : ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) ≤ Δ / 4 * (l * d * J) :=
    mul_le_mul_of_nonneg_right h8 h9
  have h10 : (l * ((N : ℝ) + 1) / r + s₃) * (6 * (d : ℝ) * N * J) =
      ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) + 6 * (d : ℝ) * N * s₃ * J := by ring
  have h11 : Δ / 4 * (l * d * J) = l * d * Δ * J / 4 := by ring
  linarith

end ExplicitBounds2.SubspaceTheorem2
