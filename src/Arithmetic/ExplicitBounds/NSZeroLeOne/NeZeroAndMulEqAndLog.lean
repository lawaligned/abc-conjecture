import Arithmetic.ExplicitBounds.NSZeroLeOne.Defs
import Arithmetic.ExplicitBounds.NSZeroLeOne.ZeroLeLogNormAnd
import Arithmetic.ExplicitBounds.NSZeroLeOne.NeZeroAndInfinitePlaceLeExpOneAdd
import Arithmetic.NSFactPrimeField.FinPowAddOneNamespace

section

noncomputable section

namespace ExplicitBounds2.NSZeroLeOne

open _root_.NumberField Module

private theorem zero_le_oneAdd (F : Type) [Field F] [NumberField F] : 0 ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
  add_nonneg zero_le_one <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem ne_zero_and_mul_eq_and_log {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 1 ≤ r) (y : 𝓞 F)
    (hy : y ≠ 0) :
    ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4
        F ∧
      Arithmetic2.NSFactPrimeField.logMaxOne (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧
      Arithmetic2.NSFactPrimeField.logMaxOne α ≤ Arithmetic2.NSFactPrimeField.logMaxOne y / r + finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have x2 := zero_le_oneAdd F
  have hN := (zero_le_logNorm_and y hy).1
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨g, hg⟩ : ∃ g : InfinitePlace F → ℝ,
      ∀ w, g w = (logNorm y / finrank ℚ F - Real.log (w (y : F))) / r := ⟨_, fun _ ↦ rfl⟩
  have h6 : ∀ w, (r : ℝ) * g w = logNorm y / finrank ℚ F - Real.log (w (y : F)) := fun w ↦ by
    rw [hg, mul_div_assoc', mul_div_cancel_left₀ _ hr'.ne']
  have x3 : ∑ w, (w.mult : ℝ) * g w = 0 := by
    have : ∑ w, (w.mult : ℝ) * g w = ((∑ w : InfinitePlace F, (w.mult : ℝ)) *
        (logNorm y / finrank ℚ F) -
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hg]; ring
    rw [this, hm, sum_infinitePlace_mult_mul_log_eq_logNorm y hy, mul_div_cancel₀ _ hd.ne', sub_self, zero_div]
  obtain ⟨ζ, -, h8, hζ⟩ := ne_zero_and_infinitePlace_le_exp_oneAdd (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun w ↦ Real.exp (g w)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Ideal.absNorm_top, Nat.cast_one]
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum, x3, Real.exp_zero]
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast h8
  have h9 : ∀ w : InfinitePlace F, 0 < w (ζ : F) := fun w ↦ InfinitePlace.pos_iff.2 hζ'
  have h10 : ∀ w, Real.log (w (ζ : F)) ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F + g w := fun w ↦ by
    rw [Real.log_le_iff_le_exp (h9 w), Real.exp_add]
    exact hζ w
  obtain ⟨ρ, h11⟩ : ∃ ρ : InfinitePlace F → ℝ,
      ∀ w, ρ w = Real.log (w (ζ : F)) - (Arithmetic2.NSFactPrimeField.oneAddLog4 F + g w) := ⟨_, fun _ ↦ rfl⟩
  have h14 : ∀ w, ρ w ≤ 0 := fun w ↦ by
    rw [h11]
    exact sub_nonpos.2 (h10 w)
  have h15 : ∀ w, (w.mult : ℝ) * ρ w ≤ 0 := fun w ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (h14 w)
  have h16 : logNorm ζ = finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F + ∑ w, (w.mult : ℝ) * ρ w := by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (ζ : F)) =
        w.mult * Arithmetic2.NSFactPrimeField.oneAddLog4 F + w.mult * g w + w.mult * ρ w := fun w ↦ by rw [h11]; ring
    rw [← sum_infinitePlace_mult_mul_log_eq_logNorm ζ h8, Finset.sum_congr rfl fun w _ ↦ e w,
      Finset.sum_add_distrib, Finset.sum_add_distrib, x3, ← Finset.sum_mul, hm, add_zero]
  have h17 : ∀ w, ∑ w', (w'.mult : ℝ) * ρ w' ≤ ρ w := fun w ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    refine add_le_of_le_of_nonpos ?_ (Finset.sum_nonpos fun w' _ ↦ h15 w')
    exact (mul_le_mul_of_nonpos_right InfinitePlace.one_le_mult (h14 w)).trans_eq (one_mul _)
  have h18 : logNorm ζ ≤ finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F := by
    rw [h16]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun w _ ↦ h15 w)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = |Algebra.norm ℤ ζ| := ⟨_, rfl⟩
  have h19 : ζ * α = s := by rw [mul_comm, hα, hs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hs0 : s ≠ 0 := hs ▸ abs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 h8)
  have h20 : Real.log |(s : ℝ)| = logNorm ζ := by
    rw [hs, Int.cast_abs, abs_abs]
    rfl
  refine ⟨ζ, α, s, hs0, h19, h20 ▸ h18, ?_, ?_⟩
  · refine logMax_le6 _ (add_nonneg (div_nonneg hN hd.le)
      (mul_nonneg hr'.le x2)) fun w ↦ ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    change w ((y : F) * (ζ : F) ^ r) ≤ _
    rw [map_mul, map_pow, ← Real.log_le_iff_le_exp (mul_pos hwy (pow_pos (h9 w) r)),
      Real.log_mul hwy.ne' (pow_pos (h9 w) r).ne', Real.log_pow]
    have h := mul_le_mul_of_nonneg_left (h10 w) hr'.le
    rw [mul_add, h6] at h
    linear_combination h
  · refine logMax_le6 _ (add_nonneg
      (div_nonneg (Real.log_nonneg (le_max_left _ _)) hr'.le) (mul_nonneg hd.le x2)) fun w ↦ ?_
    have hF : (ζ : F) * α = s := by
      rw [← map_intCast (algebraMap (𝓞 F) F), ← h19, map_mul]
    have hα' : (α : F) ≠ 0 := right_ne_zero_of_mul (hF ▸ Int.cast_ne_zero.2 hs0)
    have h22 : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hw : w (ζ : F) * w (α : F) = |(s : ℝ)| := by
      rw [← map_mul, hF, InfinitePlace.map_intCast, Int.norm_eq_abs]
    have h24 : Real.log (w (α : F)) = logNorm ζ - Real.log (w (ζ : F)) := by
      rw [← h20, ← hw, Real.log_mul (h9 w).ne' h22.ne']
      ring
    have h25 : -g w ≤ Arithmetic2.NSFactPrimeField.logMaxOne y / r := by
      have h3 : -g w = (Real.log (w (y : F)) - logNorm y / finrank ℚ F) / r := by
        rw [hg]
        ring
      rw [h3, div_le_div_iff_of_pos_right hr']
      linear_combination log_le_logMax y hy w + div_nonneg hN hd.le
    rw [← Real.log_le_iff_le_exp h22, h24, h16]
    linear_combination h17 w + h25 + x2 + h11 w

end ExplicitBounds2.NSZeroLeOne
