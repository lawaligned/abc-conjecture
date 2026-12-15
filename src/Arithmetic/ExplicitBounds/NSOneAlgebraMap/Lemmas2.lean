import Arithmetic.ExplicitBounds.NSOneAlgebraMap.Value2AlgebraMapAlgebraicNumbers2Comp
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.RangeFlatMulPowNatDegree

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

private theorem mul_pow_le_add (x : ℝ) (hx : 0 ≤ x) : 3360 * x ^ 6 ≤ (x + 2) ^ 10 := by
  have h : 0 ≤ x ^ 10 + 20 * x ^ 9 + 180 * x ^ 8 + 960 * x ^ 7 + 8064 * x ^ 5 + 13440 * x ^ 4 +
      15360 * x ^ 3 + 11520 * x ^ 2 + 5120 * x + 1024 := by positivity
  nlinarith [h]

theorem fn29 : FieldNumberFieldStruct2 := by
  intro K _ _ δ Λ L M i Ω _ _ Pred36 y A hM hA
  have hδ : 1 ≤ δ := by
    rcases Nat.eq_zero_or_pos δ with h0 | h
    · exfalso
      have hg : M.g = 1 := (Polynomial.Monic.natDegree_eq_zero M.monic).1
          (by have := M.degree; omega)
      have h1 := hM.1
      rw [hg] at h1
      simp [value2] at h1
    · exact h
  obtain ⟨hd, hd', hh⟩ := rangeFlat_mul_pow_natDegree M hδ A hA.1 fun j => (hA.2 j).1
  refine ⟨rangeFlatMapEq M δ (2 * δ ^ 4) A, ?_, ?_⟩
  · have hL : 0 ≤ L := ((hA.2 0).2 0).trans' (Real.log_nonneg (le_max_left _ _))
    have hΛ : 0 ≤ Λ := ((M.sized.1.2 0).2 0).trans' (Real.log_nonneg (le_max_left _ _))
    refine sized4 (by positivity) hd hd' (hh.trans ?_)
    have hx : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    have x2 := mul_pow_le_add (δ : ℝ) (by positivity)
    have h3 : (δ : ℝ) ^ 3 ≤ (δ : ℝ) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
    have h5 : (δ : ℝ) ^ 5 ≤ (δ : ℝ) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
    have h6 : 0 ≤ (δ : ℝ) ^ 6 * Λ := by positivity
    calc Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * sumMemSupportSumMem A
        ≤ Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * (((2 * δ ^ 3 : ℕ) + 1) ^ 2 * Real.exp L) :=
          mul_le_mul_of_nonneg_left (sumMem_le_add_one_pow_mul_exp hA) (Real.exp_pos _).le
      _ ≤ Real.exp ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * (Real.exp
          (2 * δ ^ 3 : ℕ) ^ 2 * Real.exp L) := by
          gcongr
          exact Real.add_one_le_exp _
      _ ≤ Real.exp (L + (δ + 2) ^ 10 * (Λ + 1)) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right x2 hΛ, mul_le_mul_of_nonneg_right h5 hΛ]
  · have h := value2_algebraMap_algebraicNumbers2_comp_value2 M i Pred36 y hM δ (2 * δ ^ 4) A
    rwa [show δ * (2 * δ ^ 4) + 1 = 2 * δ ^ 5 + 1 by ring] at h

end ExplicitBounds2.NSOneAlgebraMap
