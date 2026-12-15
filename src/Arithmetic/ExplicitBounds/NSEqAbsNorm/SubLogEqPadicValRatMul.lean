import Arithmetic.ExplicitBounds.NSEq.LiesOver

section

noncomputable section
namespace ExplicitBounds2.NS393.NSEqAbsNorm
open NumberField IsDedekindDomain

namespace NSMulEqAdd

variable {L : Type} [Field L] [NumberField L]

theorem mul_eq_add3 (w : NSEq.heightOneSpectrumSectionVariable L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    NSEq.subLogValuation w (a * b) =
    NSEq.subLogValuation w a + NSEq.subLogValuation w b := by
  unfold NSEq.subLogValuation
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem subLog_eq_zero {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hq : NSEq.LiesOver2 w q)
    {n : ℕ} (hn : ¬ q ∣ n) :
    NSEq.subLogValuation w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map
        (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have h6 : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [NSEq.subLogValuation, h6]

theorem subLog_eq_padicValNat_mul {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hq : NSEq.LiesOver2 w q) {n : ℕ} (hn
    : n ≠ 0) :
    NSEq.subLogValuation w (n : L) = padicValNat q n * NSEq.subLogValuation w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have h6 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have h8 : NSEq.subLogValuation w ((q : L) ^ k) = k * NSEq.subLogValuation w (q : L) := by
    unfold NSEq.subLogValuation
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, mul_eq_add3 w (pow_ne_zero k h6) (Nat.cast_ne_zero.2 hm0), h8,
    subLog_eq_zero hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem subLog_eq_padicValRat_mul {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hq : NSEq.LiesOver2 w q) {r : ℚ} (hr
    : r ≠ 0) :
    NSEq.subLogValuation w (r : L) = padicValRat q r * NSEq.subLogValuation w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : NSEq.subLogValuation w (r.num : L) = NSEq.subLogValuation w (r.num.natAbs : L) := by
    unfold NSEq.subLogValuation
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have h6 : NSEq.subLogValuation w (r : L) = NSEq.subLogValuation w (r.num : L) -
      NSEq.subLogValuation w (r.den : L) := by
    rw [Rat.cast_def]
    unfold NSEq.subLogValuation
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2
      (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [h6, habs, subLog_eq_padicValNat_mul hq hnum, subLog_eq_padicValNat_mul hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

variable [IsGalois ℚ L]

end NSMulEqAdd

end ExplicitBounds2.NS393.NSEqAbsNorm
