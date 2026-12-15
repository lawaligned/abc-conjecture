import Arithmetic.V.NSExistsFiniteImp.MvPolynomialImpZeroLt

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
namespace NSCommRingFintype
open Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
namespace ZeroLtImpStructToAbsoluteValue

theorem sum_le7 {F ι : Type} [Field F] {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w)
    (s : Finset ι) (a : ι → F)
    {x : ℝ} (hx : 0 ≤ x) (h : ∀ i ∈ s, w (a i) ≤ x) : w (∑ i ∈ s, a i) ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (hw _ _).trans (sup_le (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem le_one13 {F : Type} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) (n : ℕ) :
    w n ≤ 1 :=
  hw.apply_natCast_le_one (by simp) (map_one w)

theorem struct_toAbsoluteValue_one_div (B : ℕ) (hB : 0 < B) : NSCommRingFintype.Struct8 (NormedField.toAbsoluteValue ℂ) B (1 / B) := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨by positivity, by rw [div_le_one hB0]; exact hB', ?_, ?_⟩
  · intro ι s a x hs hx h
    simp only [NormedField.toAbsoluteValue_apply] at h ⊢
    have h1 : ‖∑ i ∈ s, a i‖ ≤ s.card * x := by
      refine (norm_sum_le _ _).trans ?_
      have := Finset.sum_le_card_nsmul s (fun i => ‖a i‖) x h
      simpa [nsmul_eq_mul] using this
    have h2 : (s.card : ℝ) * x ≤ B * x :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hx
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB0, mul_comm x]
    exact h1.trans h2
  · intro n hn _
    simp only [NormedField.toAbsoluteValue_apply, Complex.norm_natCast]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (div_le_one_of_le₀ hB' hB0.le).trans this

theorem struct_factorial (B : ℕ) (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w) : NSCommRingFintype.Struct8 w B (w B.factorial) := by
  have hle := le_one13 hw B.factorial
  refine ⟨w.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)), hle, ?_, ?_⟩
  · intro ι s a x _ hx h
    exact (mul_le_of_le_one_left (w.nonneg _) hle).trans (sum_le7 hw s a hx h)
  · intro n hn hnB
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hn hnB
    rw [hk, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (w.nonneg _) (le_one13 hw k)

end ExplicitBounds2.CountingFieldsBounds2.NSCommRingFintype.ZeroLtImpStructToAbsoluteValue

namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
namespace NSCommRingFintype
open Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype

theorem zeroLt30 : NSCommRingFintype.ZeroLtImpStructToAbsoluteValue := fun B hB =>
  ⟨ZeroLtImpStructToAbsoluteValue.struct_toAbsoluteValue_one_div B hB, fun F _ _ w hw => ZeroLtImpStructToAbsoluteValue.struct_factorial B F w hw⟩

end ExplicitBounds2.CountingFieldsBounds2.NSCommRingFintype
