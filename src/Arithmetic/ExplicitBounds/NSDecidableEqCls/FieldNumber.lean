import Arithmetic.ExplicitBounds.NSDecidableEqCls.FieldNumberFieldIsGalois

section

noncomputable section

namespace ExplicitBounds2.NSDecidableEqCls

open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem subLog_mul_eq_subLog_add_subLog (w : NSEq.heightOneSpectrumSectionVariable L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    NSEq.subLogValuation w (y * y') = NSEq.subLogValuation w y + NSEq.subLogValuation w y' := by
  unfold NSEq.subLogValuation
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

theorem subLog_div_eq_subLog_sub_subLog (w : NSEq.heightOneSpectrumSectionVariable L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    NSEq.subLogValuation w (y / y') = NSEq.subLogValuation w y - NSEq.subLogValuation w y' := by
  have h := subLog_mul_eq_subLog_add_subLog w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

theorem subLog_pow_eq_mul2 (w : NSEq.heightOneSpectrumSectionVariable L) (y : L) (n : ℕ) : NSEq.subLogValuation w (y ^ n) = n *
    NSEq.subLogValuation w y := by
  unfold NSEq.subLogValuation
  rw [map_pow, WithZero.log_pow]
  ring

theorem subLog_sub_eq_subLog (w : NSEq.heightOneSpectrumSectionVariable L) (y : L) : NSEq.subLogValuation w (-y) =
    NSEq.subLogValuation w y := by
  unfold NSEq.subLogValuation
  rw [Valuation.map_neg]

theorem valuation_le_one_iff_zero_le_subLog (w : NSEq.heightOneSpectrumSectionVariable L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ NSEq.subLogValuation w y) ∧ (w.valuation L y = 1 ↔
        NSEq.subLogValuation w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold NSEq.subLogValuation
  refine ⟨?_, ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem valuation_eq_one {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw :
    NSEq.LiesOver2 w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem zero_lt_subLog2 {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q) : 0 <
    NSEq.subLogValuation w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  obtain ⟨h1, h2⟩ := valuation_le_one_iff_zero_le_subLog w (Nat.cast_ne_zero.2 hw.1.ne_zero)
  exact (h1.1 hlt.le).lt_of_ne fun h ↦ hlt.ne (h2.2 h.symm)

theorem subLog_eq_zero {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q)
    {m : ℕ} (hm : ¬ q ∣ m) :
    NSEq.subLogValuation w (m : L) = 0 := by
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm (dvd_zero q))
  refine (valuation_le_one_iff_zero_le_subLog w hm0).2.1 ?_
  exact_mod_cast valuation_eq_one hw (u := m) (by exact_mod_cast hm)

theorem subLog_eq_subLog {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q) {n : ℕ}
    (hn : n ≠ 0) :
    NSEq.subLogValuation w (n : L) = padicValNat q n * NSEq.subLogValuation w (q : L) := by
  have h6 : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h ↦ h6 (h ▸ dvd_zero q)
  have h8 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
  rw [Nat.cast_mul, Nat.cast_pow, subLog_mul_eq_subLog_add_subLog w (pow_ne_zero _ h8) hm0, subLog_pow_eq_mul2,
    subLog_eq_zero hw h6, Nat.factorization_def n hw.1, add_zero]

theorem subLog_eq_padicValInt_mul_subLog {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q) {m : ℤ}
    (hm : m ≠ 0) :
    NSEq.subLogValuation w (m : L) = padicValInt q m * NSEq.subLogValuation w (q : L) := by
  have key : NSEq.subLogValuation w (m : L) = NSEq.subLogValuation w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h <;> conv_lhs => rw [h]
    · rw [Int.cast_natCast]
    · rw [Int.cast_neg, Int.cast_natCast, subLog_sub_eq_subLog]
  rw [key, subLog_eq_subLog hw (Int.natAbs_ne_zero.2 hm)]
  rfl

theorem subLog_eq_padicValRat_mul_subLog {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q) {a : ℚ}
    (ha : a ≠ 0) :
    NSEq.subLogValuation w (a : L) = padicValRat q a * NSEq.subLogValuation w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, subLog_div_eq_subLog_sub_subLog w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    subLog_eq_padicValInt_mul_subLog hw hnum, subLog_eq_subLog hw a.den_nz, padicValRat]
  ring

theorem one_le_one5 (w : NSEq.heightOneSpectrumSectionVariable L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 :=
  w.valuation_le_one (⟨x, hx⟩ : 𝓞 L)

theorem fieldNumber53 : FieldNumberFieldLiesOver2ImpNe := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < NSEq.subLogValuation w (q : L) := Int.cast_pos.2 (zero_lt_subLog2 hw)
  refine ⟨fun a ha ↦ ?_, fun y y' hy hy' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [NSEq.divDefValuationLe, subLog_eq_padicValRat_mul_subLog hw ha, Int.cast_mul, mul_div_assoc, div_self
      hq.ne', mul_one]
  · rw [NSEq.divDefValuationLe, NSEq.divDefValuationLe, NSEq.divDefValuationLe,
      subLog_mul_eq_subLog_add_subLog w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuation_le_one_iff_zero_le_subLog w hy
    rw [h1, h2, NSEq.divDefValuationLe, le_div_iff₀ hq, zero_mul, div_eq_zero_iff, or_iff_left
        hq.ne']
    constructor <;> norm_cast

theorem fieldNumber45 : FieldNumberFieldLiesOver2 := by
  intro L _ _ w q v y y' hw fn94 hyy' hy hy'
  have h6 : (v : L) ≠ 0 := Int.cast_ne_zero.2 fn94
  have hy0 := left_ne_zero_of_mul_eq_one hyy'
  have h8 := right_ne_zero_of_mul_eq_one hyy'
  have hint : ∀ z : L, z ≠ 0 → IsIntegral ℤ ((v : L) * z) → 0 ≤ NSEq.subLogValuation w (v : L) +
      NSEq.subLogValuation w z :=
    fun z hz h ↦ subLog_mul_eq_subLog_add_subLog w h6 hz ▸
      (valuation_le_one_iff_zero_le_subLog w (mul_ne_zero h6 hz)).1.1
        (one_le_one5 w h)
  have h1 := hint y hy0 hy
  have h2 := hint y' h8 hy'
  have h3 : NSEq.subLogValuation w y + NSEq.subLogValuation w y' = 0 := by
    rw [← subLog_mul_eq_subLog_add_subLog w hy0 h8, hyy']
    simp [NSEq.subLogValuation]
  rw [subLog_eq_padicValInt_mul_subLog hw fn94] at h1 h2
  have eqGt5 : |NSEq.subLogValuation w y| ≤ (padicValInt q v : ℤ) * NSEq.subLogValuation w (q : L) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hq : (0 : ℝ) < NSEq.subLogValuation w (q : L) := Int.cast_pos.2 (zero_lt_subLog2 hw)
  rw [NSEq.divDefValuationLe, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact_mod_cast eqGt5

end ExplicitBounds2.NSDecidableEqCls
