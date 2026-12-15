import Arithmetic.ExplicitBounds.NSFieldCharZero.FieldNumberFieldExists
import Arithmetic.ExplicitBounds.NSEqAbsNorm.RingCharAsIdealTheorem
import Arithmetic.ExplicitBounds.NSEq.ValuationEqOne

section

noncomputable section
namespace ExplicitBounds2.NSFieldCharZero2.LabelledNetwork.FieldNumberFieldExists
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem eq_one6 (w : FinitePlace F) {m : ℕ} (h : ¬ NSEqAbsNorm.ringCharAsIdealTheorem w ∣ m) :
    w (m : F) = 1 := by
  have hnot : (m : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
    rw [NSEqAbsNorm.mem_asIdeal_iff_ringChar]
    exact h
  have h' := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (m : 𝓞 F)).mpr hnot
  rw [FinitePlace.norm_embedding_eq] at h'
  simpa using h'

theorem padicNorm_pow_eq_inv (p : ℕ) [Fact p.Prime] (k : ℕ) : padicNorm p ((p : ℚ) ^ k) =
    ((p : ℚ)⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, pow_succ]

theorem eq308 (w : FinitePlace F) {f : ℕ} (h6 : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = NSEqAbsNorm.ringCharAsIdealTheorem w ^ f) (m : ℕ) :
    w (m : F) = ((padicNorm (NSEqAbsNorm.ringCharAsIdealTheorem w) m : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have := w.maximalIdeal.isPrime
  have : Fact (NSEqAbsNorm.ringCharAsIdealTheorem w).Prime := ⟨NSEqAbsNorm.ringChar_prime w⟩
  have he : 0 < w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
  rcases eq_or_ne m 0 with rfl | hm
  · simp [(Nat.mul_pos he h6).ne']
  obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm _ (NSEqAbsNorm.ringChar_prime
      w).ne_one
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, eq_one6 w hm',
    NSEqAbsNorm.ringChar_eq_absNorm_asIdeal, hf, Nat.cast_mul, padicNorm.mul, Nat.cast_pow (α := ℚ),
        padicNorm_pow_eq_inv,
    (padicNorm.nat_eq_one_iff m').mpr hm']
  push_cast
  ring

theorem eq_padicNorm_ringChar_pow (w : FinitePlace F) {f : ℕ} (h6 : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = NSEqAbsNorm.ringCharAsIdealTheorem w ^ f) (z : ℤ) :
    w (z : F) = ((padicNorm (NSEqAbsNorm.ringCharAsIdealTheorem w) z : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (NSEqAbsNorm.ringCharAsIdealTheorem w).Prime := ⟨NSEqAbsNorm.ringChar_prime w⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using eq308 w h6 hf m
  · simpa [padicNorm.neg] using eq308 w h6 hf m

theorem eq_padicNorm_ringChar_pow_ramificationIdx_mul (w : FinitePlace F) {f : ℕ} (h6 : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = NSEqAbsNorm.ringCharAsIdealTheorem w ^ f) (x : ℚ) :
    w (x : F) = ((padicNorm (NSEqAbsNorm.ringCharAsIdealTheorem w) x : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (NSEqAbsNorm.ringCharAsIdealTheorem w).Prime := ⟨NSEqAbsNorm.ringChar_prime w⟩
  conv_rhs => rw [← Rat.num_div_den x, padicNorm.div]
  rw [Rat.cast_def, map_div₀, eq_padicNorm_ringChar_pow w h6 hf, eq308 w h6 hf, Rat.cast_div, div_pow]

theorem le_absNorm_asIdeal_inv (w : FinitePlace F) {x : F} (h : w x < 1) :
    w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  obtain ⟨h2, x2⟩ := NSEqAbsNorm.eq_absNorm_asIdeal_pow_of_le_absNorm F w
  have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast (by omega : 1 ≤ _)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
    positivity
  obtain ⟨k, hk⟩ := x2 x hx
  rw [hk] at h ⊢
  have hlt : -k < 0 := by
    by_contra hc
    exact (not_le.mpr h) (one_le_zpow₀ hN (not_lt.mp hc))
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hN (by omega)

end ExplicitBounds2.NSFieldCharZero2.LabelledNetwork.FieldNumberFieldExists

namespace ExplicitBounds2.NSFieldCharZero2.LabelledNetwork
open NumberField IsDedekindDomain NSFieldCharZero2.LabelledNetwork.FieldNumberFieldExists

theorem fieldNumber17 : FieldNumberFieldExists := by
  intro F _ _
  classical
  have hex : ∀ w : FinitePlace F, ∃ f, 0 < f ∧ Ideal.absNorm w.maximalIdeal.asIdeal =
      NSEqAbsNorm.ringCharAsIdealTheorem w ^ f := by
    intro w
    have := w.maximalIdeal.isMaximal
    obtain ⟨p, f, hf, hpP, hp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.maximalIdeal.asIdeal
    have hpq : NSEqAbsNorm.ringCharAsIdealTheorem w = p :=
      (Nat.prime_dvd_prime_iff_eq (NSEqAbsNorm.ringChar_prime w) hp).mp
          ((NSEqAbsNorm.mem_asIdeal_iff_ringChar w p).mp hpP)
    exact ⟨f, hf, hpq ▸ hN⟩
  choose f h6 hf using hex
  set e : FinitePlace F → ℕ := fun w => w.maximalIdeal.asIdeal.ramificationIdx ℤ
  have he : ∀ w, 0 < e w := fun w => by
    have := w.maximalIdeal.isPrime
    exact Ideal.ramificationIdx_pos _ ℤ
  refine ⟨fun w => ⟨NSEqAbsNorm.ringCharAsIdealTheorem w, NSEqAbsNorm.ringChar_prime w⟩, fun w => e w * f w, fun w =>
    ⟨Nat.mul_pos (he w) (h6 w), eq_padicNorm_ringChar_pow_ramificationIdx_mul w (h6 w) (hf w), ?_, fun x hx =>
        le_absNorm_asIdeal_inv w hx⟩, fun S => ?_⟩
  · rw [hf w]
    exact Nat.pow_le_pow_right (NSEqAbsNorm.ringChar_prime w).pos (Nat.le_mul_of_pos_left _ (he w))
  ·
    have hdvd : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ^ (e w - 1) ∣ differentIdeal ℤ
        (𝓞 F) := by
      intro w
      have hq := NSEqAbsNorm.ringChar_prime w
      have : (Ideal.span {((NSEqAbsNorm.ringCharAsIdealTheorem w : ℕ) : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
      refine pow_sub_one_dvd_differentIdeal (p := Ideal.span {((NSEqAbsNorm.ringCharAsIdealTheorem w : ℕ) : ℤ)}) ℤ
        w.maximalIdeal.asIdeal _ (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      have h := pow_multiplicity_dvd w.maximalIdeal.asIdeal
          (Ideal.span {((NSEqAbsNorm.ringCharAsIdealTheorem w : ℕ) : 𝓞 F)})
      rwa [NSEqAbsNorm.multiplicity_asIdeal_span_ringChar] at h
    have hsum := NSEq.sum_mem_mul_log_absNorm_asIdeal_le S (fun w => w.maximalIdeal) (fun w => e w - 1)
      (Finset.prod_dvd_of_coprime (fun a _ b _ hab => NSEq.isCoprime_asIdeal_pow_asIdeal
        (fun h => hab (FinitePlace.maximalIdeal_injective h)) _ _) fun w _ => hdvd w)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) hsum
    have he1 : 1 ≤ e w := he w
    rw [hf w]
    push_cast [Nat.cast_sub he1]
    rw [Real.log_pow]
    ring

end ExplicitBounds2.NSFieldCharZero2.LabelledNetwork
