import Arithmetic.ExplicitBounds.NSFieldNumberField.IntegralIsIntegralZero
import Mathlib.RingTheory.Algebraic.Denominator

section

noncomputable section

namespace ExplicitBounds2.NSFieldNumberField.NSAevalEqAeval2

open NumberField IsDedekindDomain Polynomial

variable {F : Type} [Field F] [NumberField F]

theorem algebraMap_lt_one_iff (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
    FinitePlace.mk v (algebraMap (𝓞 F) F a) < 1 ↔ a ∈ v.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_lt_one_iff_mem F v a

theorem one_le_one (w : FinitePlace F) {u : F} (hu : IsIntegral ℤ u) : w u ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨u, hu⟩ : 𝓞 F)

theorem isIntegral3 {u : F} (hu : ∀ w : FinitePlace F, w u ≤ 1) :
    IsIntegral ℤ u := by
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F u fun v => by
    have h := hu (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_le_one] at h
    exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 h
  exact RingOfIntegers.isIntegral_coe a

theorem le_one13 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using one_le_one w (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))

theorem eq_one (w : FinitePlace F) {q c : ℕ} (hq : q.Prime) (hc : ¬ q ∣ c)
    (hw : w (q : F) < 1) :
    w (c : F) = 1 := by
  refine le_antisymm (le_one13 w c) (not_lt.1 fun h => ?_)
  have mem : ∀ n : ℕ, w (n : F) < 1 → (n : 𝓞 F) ∈ (FinitePlace.maximalIdeal w).asIdeal :=
      fun n hn =>
    (algebraMap_lt_one_iff _ _).1 (by rwa [FinitePlace.mk_maximalIdeal, map_natCast])
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hc)).map
    (Int.castRingHom (𝓞 F))
  simp only [eq_intCast, Int.cast_natCast] at hab
  refine (FinitePlace.maximalIdeal w).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [← hab]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem q hw)) (Ideal.mul_mem_left _ _ (mem c h))

theorem isIntegral_pow_add_one {q : ℕ} (hq : q.Prime) {u : F} (hu : IsIntegral ℤ u)
    (hw : ∀ w : FinitePlace F, w (q : F) < 1 → w u < 1) : ∃ k : ℕ,
        IsIntegral ℤ (u ^ (k + 1) / q) := by
  let a : 𝓞 F := ⟨u, hu⟩
  have ha : algebraMap (𝓞 F) F a = u := rfl
  have h6 : a ∈ (Ideal.span {(q : 𝓞 F)}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨tendstoAtTop, x2⟩
    have h8 : (q : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
    have h9 : J ≠ ⊥ := fun h => h8 (by simpa [h] using tendstoAtTop (Ideal.mem_span_singleton_self _))
    let v : HeightOneSpectrum (𝓞 F) := ⟨J, x2, h9⟩
    have hqv : FinitePlace.mk v (q : F) < 1 := by
      rw [← map_natCast (algebraMap (𝓞 F) F), algebraMap_lt_one_iff]
      exact tendstoAtTop (Ideal.mem_span_singleton_self _)
    have := hw _ hqv
    rw [← ha] at this
    exact (algebraMap_lt_one_iff v a).1 this
  obtain ⟨n, hn⟩ := h6
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hn
  have hb' := congrArg (algebraMap (𝓞 F) F) hb
  simp only [map_mul, map_pow, map_natCast, ha] at hb'
  have h8 : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  refine ⟨n, ?_⟩
  have heq : u ^ (n + 1) / q = u * algebraMap (𝓞 F) F b := by
    rw [div_eq_iff h8, pow_succ, ← hb']
    ring
  rw [heq]
  exact hu.mul (RingOfIntegers.isIntegral_coe b)

theorem aeval_eq_aeval2 (τ : F →+* ℂ) (x : F) (R : ℚ[X]) : aeval (τ x) R = τ (aeval x R) :=
  aeval_algHom_apply τ.toRatAlgHom x R

omit [NumberField F] in
theorem isIntegral_iff_isIntegral (τ : F →+* ℂ) (u : F) : IsIntegral ℤ (τ u) ↔ IsIntegral ℤ u :=
  isIntegral_algHom_iff τ.toIntAlgHom τ.injective

end ExplicitBounds2.NSFieldNumberField.NSAevalEqAeval2

namespace ExplicitBounds2.NSFieldNumberField

open NumberField Polynomial NSFieldNumberField.NSAevalEqAeval2

theorem fieldNumber18 : FieldNumberFieldRingHomImpPrime := by
  intro F _ _ τ m q x R h6 hq hqm hw
  have h8 : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  have halg : IsAlgebraic ℤ ((q : F) * aeval x R) :=
    IsFractionRing.isAlgebraic_iff ℤ ℚ F |>.mpr (.of_finite ℚ _)
  obtain ⟨e, c, hqc, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd halg.natDenominator_ne_zero q
      hq.ne_one
  have h9 := Algebra.isIntegral_natDenominator_smul ((q : F) * aeval x R)
  rw [nsmul_eq_mul, hD] at h9
  push_cast at h9
  have hc : IsIntegral ℤ ((c : F) * ((q : F) * aeval x R)) :=
      isIntegral3 fun w => by
    by_cases hwq : w (q : F) < 1
    · rw [map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg w _) (le_one13 w c)).trans (hw w hwq).le
    · have h1 : w (q : F) = 1 := le_antisymm (le_one13 w q) (not_lt.1 hwq)
      have := one_le_one w h9
      simpa [map_mul, map_pow, h1] using this
  obtain ⟨k, hk⟩ := isIntegral_pow_add_one hq hc fun w hwq => by
    rw [map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg w _) (le_one13 w c)).trans_lt (hw w hwq)
  have hR : aeval (τ x) (C ((c : ℚ) * q) * R) = τ ((c : F) * ((q : F) * aeval x R)) := by
    rw [aeval_eq_aeval2]
    simp [mul_assoc]
  have hτ : IsIntegral ℤ (aeval (τ x) (C ((c : ℚ) * q) * R) ^ (k + 1) / q) := by
    rw [hR, ← map_pow, ← map_natCast τ q, ← map_div₀, isIntegral_iff_isIntegral]
    exact hk
  have h10 := h6 (C ((c : ℚ) * q) * R) q k hq hqm hτ
  rw [hR, ← map_natCast τ q, ← map_div₀, isIntegral_iff_isIntegral,
    show (c : F) * ((q : F) * aeval x R) / q = c * aeval x R by field_simp] at h10
  intro w hwq
  have := one_le_one w h10
  rwa [map_mul, NSAevalEqAeval2.eq_one w hq hqc hwq, one_mul] at this

end ExplicitBounds2.NSFieldNumberField
