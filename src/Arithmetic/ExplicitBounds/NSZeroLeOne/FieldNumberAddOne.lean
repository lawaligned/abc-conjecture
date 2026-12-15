import Arithmetic.ExplicitBounds.NSZeroLeOne.AbsInlEqGtRescaleBy
import Arithmetic.ExplicitBounds.NSZeroLeOne.LogMaxOneLeFinrankAddMul
import Arithmetic.ExplicitBounds.NSZeroLeOne.AbsInlNeZeroAnd
import Arithmetic.ExplicitBounds.NSZeroLeOne.LogMaxAbsInlLeMulFinrankMulAnd
import Arithmetic.ExplicitBounds.NSZeroLeOne.NeZeroAndMulEqAndLog
import Arithmetic.ExplicitBounds.NSZeroLeOne.NeZeroAndNeOneAndInfinitePlace
import Arithmetic.ExplicitBounds.NSZeroLeOne.SpanAddSpanSub
import Arithmetic.ExplicitBounds.NSZeroLeOne.NeZeroAndEqMulAndLogMax
import Arithmetic.ExplicitBounds.NSZeroLeOne.NeZeroAndSpan
import Arithmetic.ExplicitBounds.LogPlusMulLeLogPlus

section

noncomputable section

namespace ExplicitBounds2.NSZeroLeOne

open NumberField Module

private theorem struct21 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    {X : F} (h6 : X ≠ 0) (hX1 : X ≠ 1)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) :
    ∃ R : FinPowAdd F r, R.Struct64 X := by
  obtain ⟨a, c, hc, hac, field31, logMaxLeAdd, field171, hnc, hgcd⟩ :=
    ne_zero_and_eq_mul_and_logMax X (3 * finrank ℚ F + 1) (by positivity) hX
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have ha : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero h6 hcF (by simpa using hac.symm)
  have hb : c - a ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact hX1 (mul_right_cancel₀ hcF (by rw [← hac, one_mul]))
  have h8 := span_add_span_sub a c ha hc hb
  rw [hac, mul_div_cancel_right₀ _ hcF] at h8
  obtain ⟨finPowAdd, field57, a₂, hna, x2, fieldMulEqProdFinPow, x3, x4⟩ := aux238 r hr a ha
  obtain ⟨ub, nb, b₂, hnb, x5, mulSubEq, x6, x7⟩ := aux238 r hr (c - a) hb
  obtain ⟨finPowAddOneImp, field82, c₂, x8, sc₁, fieldMulEq, sc₂, sc₃⟩ := aux238 r hr c hc
  obtain ⟨ζ, α, field77, hsa, eα, logAbsField⟩ := ne_zero_and_mul_eq_and_log r (by omega) a ha
  obtain ⟨ξ, β, field80, x9, eβ, logAbsFieldSub⟩ := ne_zero_and_mul_eq_and_log r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, mulAddMul9, logAbsLe, logMaxLeFinrank⟩ := mulAddMul8 a c hc
  exact ⟨⟨a, c, finPowAdd, ub, finPowAddOneImp, field57, nb, field82, a₂, b₂, c₂, ζ, α, ξ, β, field77, field80, s₀, t₀, M₀, fieldMulEqProdFinPow, mulSubEq, fieldMulEq, eα,
      eβ, mulAddMul9, hc, hna, hnb, x8, hsa, x9, hM⟩,
    { hX := hac, ha, hb, field31, logMaxLeAdd, field171, field82 := hnc, gcd := hgcd, field23 := h8.trans (by gcongr)
      field77 := ⟨x2, x3, x4⟩, field80 := ⟨x5, x6, x7⟩, sc := ⟨sc₁, sc₂, sc₃⟩, logAbsField, logAbsFieldSub, logAbsLe, logMaxLeFinrank }⟩

private theorem relAeval_finrank_addOne_finrank {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (δ : ℝ) (X : F) (R : FinPowAdd F r) (hR : R.Struct64 X)
    (h9 : δ * AbcStatement2.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement2.ht X - AbcStatement2.logarithmicRadical X)
    (h10 : (addOneMulAdd (finrank ℚ F) r : ℝ) * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ AbcStatement2.ht X) :
    Arithmetic2.NSFactPrimeField.RelAevalRel (finrank ℚ F) r δ (AbcStatement2.ht X) (addOneMulAdd (finrank ℚ F) r * Arithmetic2.NSFactPrimeField.oneAddLog4 F)
        (absInlEqGtRescaleBy R) := by
  obtain ⟨h11, x2, hunit, x3⟩ := logMax_absInl_le_mul_finrank_mul_and r hr X R hR h10
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := absInl_ne_zero_and r hr δ X R hR h9 h10
  exact ⟨aeval_absInl_rel_eq R, ⟨hc, hm⟩, h11, x2, hunit, x3, hnc, hlo, hhi⟩

private theorem le_addOne (d r : ℕ) : 5 ≤ addOneMulAdd d r := by
  have := Nat.one_le_pow 3 (d + 1) d.succ_pos
  unfold addOneMulAdd mul4
  linarith [Nat.zero_le ((d + 1) * r ^ 4)]

theorem fieldNumber_addOne : Arithmetic2.NSFactPrimeField.FieldNumberField addOneMulAdd := by
  intro F _ _ d r hd hr δ x h11 hδ1 _ _ h8 h10
  subst hd
  have h5 : (5 : ℝ) ≤ addOneMulAdd (finrank ℚ F) r * Arithmetic2.NSFactPrimeField.oneAddLog4 F :=
    (Nat.cast_le.2 (le_addOne _ r)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_oneAdd3 F))
  obtain ⟨X, h6, hX1, hX, x2, h9⟩ :=
    ne_zero_and_ne_one_and_infinitePlace x δ h11.le hδ1 h8 (h5.trans h10)
  obtain ⟨R, hR⟩ := struct21 r hr h6 hX1 hX
  exact ⟨AbcStatement2.ht X, absInlEqGtRescaleBy R, x2, relAeval_finrank_addOne_finrank r hr _ X R hR h9 (h10.trans x2)⟩

end ExplicitBounds2.NSZeroLeOne
