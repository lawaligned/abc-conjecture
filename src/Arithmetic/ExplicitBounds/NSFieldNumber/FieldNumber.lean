import Arithmetic.ExplicitBounds.NSDecidableEqCls.MvPolynomialFinBool
import Arithmetic.ExplicitBounds.NSDecidableEqCls.FieldNumberFieldIsGalois

section

noncomputable section
namespace ExplicitBounds2.NS393.NSFieldNumber.NSSubLogDiv
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem subLog_mul_eq_subLog_add_subLog (w : NSEq.heightOneSpectrumSectionVariable L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠
    0) :
    NSEq.subLogValuation w (y * y') = NSEq.subLogValuation w y + NSEq.subLogValuation w y' := by
  unfold NSEq.subLogValuation
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

private theorem subLog_div_eq_subLog_sub_subLog (w : NSEq.heightOneSpectrumSectionVariable L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠
    0) :
    NSEq.subLogValuation w (y / y') = NSEq.subLogValuation w y - NSEq.subLogValuation w y' := by
  have h := subLog_mul_eq_subLog_add_subLog w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

private theorem subLog_pow_eq_mul_subLog (w : NSEq.heightOneSpectrumSectionVariable L) (y : L) (n : ℕ) : NSEq.subLogValuation w (y
    ^ n) = n * NSEq.subLogValuation w y := by
  unfold NSEq.subLogValuation
  rw [map_pow, WithZero.log_pow]
  ring

private theorem subLog_sub_eq_subLog2 (w : NSEq.heightOneSpectrumSectionVariable L) (y : L) : NSEq.subLogValuation w (-y) =
    NSEq.subLogValuation w y := by
  unfold NSEq.subLogValuation
  rw [Valuation.map_neg]

private theorem valuation_le_one_iff_zero_le_subLog (w : NSEq.heightOneSpectrumSectionVariable L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ NSEq.subLogValuation w y) ∧ (w.valuation L y = 1 ↔
        NSEq.subLogValuation w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold NSEq.subLogValuation
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  · constructor
    · intro h1
      simp [h1]
    · intro h0
      rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem zero_lt_subLog2 {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q)
    : 0 < NSEq.subLogValuation w (q : L) := by
  have h6 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 :=
        (w.valuation_lt_one_iff_mem _).2 hw.2
    simpa using h
  have h := valuation_le_one_iff_zero_le_subLog w h6
  have h1 := h.1.1 hlt.le
  have h2 : NSEq.subLogValuation w (q : L) ≠ 0 := fun h0 => hlt.ne (h.2.2 h0)
  omega

private theorem subLog_eq_zero {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw :
    NSEq.LiesOver2 w q) {m : ℕ} (hm : ¬ q ∣ m) :
    NSEq.subLogValuation w (m : L) = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero q)
  have hmem : (m : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    obtain ⟨a, b, hab⟩ :=
      (Nat.isCoprime_iff_coprime.2 (hw.1.coprime_iff_not_dvd.2 hm)).map (Int.castRingHom (𝓞 L))
    simp only [eq_intCast, Int.cast_natCast] at hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hw.2) (Ideal.mul_mem_left _ b hmem)
  have h1 : w.valuation L (m : L) = 1 := by
    have hle : w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    have hnlt : ¬ w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) < 1 :=
      fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)
    simp only [map_natCast] at hle hnlt
    exact le_antisymm hle (not_lt.1 hnlt)
  exact (valuation_le_one_iff_zero_le_subLog w (Nat.cast_ne_zero.2 hm0)).2.1 h1

private theorem subLog_eq_subLog {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q)
    {n : ℕ} (hn : n ≠ 0) :
    NSEq.subLogValuation w (n : L) = padicValNat q n * NSEq.subLogValuation w (q : L) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have h8 : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h] at h8
    exact h8 (dvd_zero q)
  have h6 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← hsplit]
  rw [Nat.cast_mul, Nat.cast_pow, subLog_mul_eq_subLog_add_subLog w (pow_ne_zero _ h6) hm0, subLog_pow_eq_mul_subLog,
    subLog_eq_zero hw h8, Nat.factorization_def n hw.1, add_zero]

private theorem subLog_eq_padicValInt_mul_subLog {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q)
    {m : ℤ} (hm : m ≠ 0) :
    NSEq.subLogValuation w (m : L) = padicValInt q m * NSEq.subLogValuation w (q : L) := by
  have key : NSEq.subLogValuation w (m : L) = NSEq.subLogValuation w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, subLog_sub_eq_subLog2]
  rw [key, subLog_eq_subLog hw (Int.natAbs_ne_zero.2 hm)]
  rfl

private theorem subLog_eq_padicValRat_mul_subLog {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q)
    {a : ℚ} (ha : a ≠ 0) :
    NSEq.subLogValuation w (a : L) = padicValRat q a * NSEq.subLogValuation w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, subLog_div_eq_subLog_sub_subLog w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    subLog_eq_padicValInt_mul_subLog hw hnum, subLog_eq_subLog hw a.den_nz, padicValRat]
  ring

end ExplicitBounds2.NS393.NSFieldNumber.NSSubLogDiv

namespace ExplicitBounds2.NS393.NSFieldNumber
open NumberField IsDedekindDomain NSSubLogDiv

theorem fieldNumber55 : NSDecidableEqCls.FieldNumberFieldLiesOver2ImpNe := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < NSEq.subLogValuation w (q : L) := Int.cast_pos.2 (zero_lt_subLog2 hw)
  refine ⟨fun a ha => ?_, fun y y' hy hy' => ?_, fun y hy => ?_⟩
  · unfold NSEq.divDefValuationLe
    rw [subLog_eq_padicValRat_mul_subLog hw ha, Int.cast_mul, mul_div_assoc, div_self hq.ne', mul_one]
  · unfold NSEq.divDefValuationLe
    rw [subLog_mul_eq_subLog_add_subLog w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuation_le_one_iff_zero_le_subLog w hy
    unfold NSEq.divDefValuationLe
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [le_div_iff₀ hq, zero_mul]
      constructor <;> intro h <;> exact_mod_cast h
    · rw [div_eq_zero_iff, or_iff_left hq.ne']
      constructor <;> intro h <;> exact_mod_cast h

end ExplicitBounds2.NS393.NSFieldNumber
