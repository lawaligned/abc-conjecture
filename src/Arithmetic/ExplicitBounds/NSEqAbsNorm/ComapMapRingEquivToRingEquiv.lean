import Arithmetic.ExplicitBounds.NSEq.FalseDefImpField

section

noncomputable section
namespace ExplicitBounds2.NS393.NSEqAbsNorm
open NumberField IsDedekindDomain

namespace NSAbsExistsLies

section NSEqAbsNorm
variable {L : Type} [Field L] [NumberField L]

theorem valuation_le_one2 (w : NSEq.heightOneSpectrumSectionVariable L) (n : ℕ) : w.valuation L (n : L) ≤
    1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

theorem valuation_lt_one_iff_mem_asIdeal (w : NSEq.heightOneSpectrumSectionVariable L) (n : ℕ) : w.valuation L (n : L) <
    1 ↔
    (n : 𝓞 L) ∈ w.asIdeal := by
  simpa using w.valuation_lt_one_iff_mem (K := L) (n : 𝓞 L)

theorem not_mem_asIdeal {w : NSEq.heightOneSpectrumSectionVariable L} {q m : ℕ} (hw : NSEq.LiesOver2 w q) (hm :
    Nat.Coprime q m) :
    (m : 𝓞 L) ∉ w.asIdeal := by
  intro h
  have hb := Nat.gcd_eq_gcd_ab q m
  rw [hm.gcd_eq_one] at hb
  have h1 : (1 : 𝓞 L) = (q : 𝓞 L) * ((q.gcdA m : ℤ) : 𝓞 L) + (m : 𝓞 L) *
      ((q.gcdB m : ℤ) : 𝓞 L) := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hb
    push_cast at this
    exact this
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw.2) (w.asIdeal.mul_mem_right _ h)))

theorem aux113 {q : ℕ} (hq : q.Prime) : ∃ w : NSEq.heightOneSpectrumSectionVariable L, NSEq.LiesOver2 w
    q := by
  have hP : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2 (Nat.prime_iff_prime_int.1 hq)
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
      (Ideal.span {(q : ℤ)}) ⊥
    (by
      intro x hx
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
      have : x = 0 := by exact_mod_cast (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))
                           (by simpa using hx)
      simp [this])
  have hmem : (q : 𝓞 L) ∈ Q := by
    have : (q : ℤ) ∈ Ideal.under ℤ Q := hQP ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  refine ⟨⟨Q, hQ, ?_⟩, hq, hmem⟩
  intro h
  rw [h, Ideal.mem_bot] at hmem
  exact hq.ne_zero (by exact_mod_cast hmem)

theorem zero_lt_lt {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q) : 0 <
    NSEq.subLogValuation w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := (valuation_lt_one_iff_mem_asIdeal w q).2 hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  simp only [NSEq.subLogValuation]
  linarith

theorem subLog_eq_zero2 {w : NSEq.heightOneSpectrumSectionVariable L} {y : L} (h : w.valuation L y = 1) :
    NSEq.subLogValuation w y = 0 := by
  simp [NSEq.subLogValuation, h]

theorem zero_le_le {w : NSEq.heightOneSpectrumSectionVariable L} {y : L} (h : w.valuation L y ≤ 1) : 0 ≤
    NSEq.subLogValuation w y := by
  by_cases h0 : w.valuation L y = 0
  · simp [NSEq.subLogValuation, h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  simp only [NSEq.subLogValuation]
  linarith

theorem one_lt_valuation {w : NSEq.heightOneSpectrumSectionVariable L} {y : L} (h : NSEq.subLogValuation w y < 0) :
    1 < w.valuation L y := by
  by_contra h'
  exact absurd (zero_le_le (not_lt.1 h')) (not_le.2 h)

theorem zero_le_divDef {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} {y : L} (hw : NSEq.LiesOver2 w q) (h :
    w.valuation L y ≤ 1) : 0 ≤
    NSEq.divDefValuationLe w q y :=
  div_nonneg (by exact_mod_cast zero_le_le h) (by exact_mod_cast (zero_lt_lt hw).le)

theorem valuation_ne_one {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} {y : L} (h :
    NSEq.divDefValuationLe w q y ≠ 0) :
    w.valuation L y ≠ 1 := by
  intro h1
  simp [NSEq.divDefValuationLe, subLog_eq_zero2 h1] at h

theorem false7 {a b : WithZero (Multiplicative ℤ)} (hb : b ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) (hab : a < b) :
        False := by
  have h10 : b ≠ 0 := ne_bot_of_gt hab
  have h11 : b.log ≤ 0 := by
    rw [← WithZero.exp_log h10, ← WithZero.exp_zero, WithZero.exp_le_exp] at hb
    exact hb
  have ha : a ≤ WithZero.exp (b.log - 1) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    rw [← WithZero.exp_log ha0, WithZero.exp_le_exp]
    rw [← WithZero.exp_log ha0, ← WithZero.exp_log h10, WithZero.exp_lt_exp] at hab
    omega
  have hn := (h (1 - b.log).toNat).1 (by
    convert ha using 2
    omega)
  rw [← WithZero.exp_log h10, WithZero.exp_le_exp] at hn
  simp only [WithZero.log_exp] at hn
  omega

variable (g : L ≃ₐ[ℚ] L)

def comapMapRingEquivToRingEquiv (w : NSEq.heightOneSpectrumSectionVariable L) : NSEq.heightOneSpectrumSectionVariable L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv : 𝓞 L →+* 𝓞 L)
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w

theorem comapMap_intValuation_eq_intValuation (w : NSEq.heightOneSpectrumSectionVariable L) (r : 𝓞 L) :
    (comapMapRingEquivToRingEquiv g w).intValuation r = w.intValuation
        (RingOfIntegers.mapRingEquiv g.toRingEquiv r) := by
  set e := RingOfIntegers.mapRingEquiv g.toRingEquiv
  have key : ∀ n : ℕ, r ∈ (comapMapRingEquivToRingEquiv g w).asIdeal ^ n ↔ e r ∈ w.asIdeal ^ n := by
    intro n
    have h1 : (comapMapRingEquivToRingEquiv g w).asIdeal = Ideal.map e.symm w.asIdeal := by
      rw [← Ideal.comap_symm, RingEquiv.symm_symm]
      rfl
    rw [h1, ← Ideal.map_pow, ← Ideal.comap_symm, RingEquiv.symm_symm, Ideal.mem_comap]
  have h : ∀ n : ℕ, (comapMapRingEquivToRingEquiv g w).intValuation r ≤ WithZero.exp (-(n : ℤ)) ↔
      w.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) := fun n => by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, key]
  rcases lt_trichotomy ((comapMapRingEquivToRingEquiv g w).intValuation r) (w.intValuation (e r)) with hl | hl | hl
  · exact (false7 (w.intValuation_le_one _) h hl).elim
  · exact hl
  · exact (false7 ((comapMapRingEquivToRingEquiv g w).intValuation_le_one _) (fun n => (h n).symm) hl).elim

theorem comapMap_valuation_eq_valuation (w : NSEq.heightOneSpectrumSectionVariable L) (y : L) : (comapMapRingEquivToRingEquiv g w).valuation L y =
    w.valuation L (g y) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have hg : ∀ r : 𝓞 L, g (algebraMap (𝓞 L) L r) =
      algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv g.toRingEquiv r) :=
    fun r => by
      change g.toRingEquiv (r : L) = _
      exact (RingOfIntegers.mapRingEquiv_apply _ r).symm
  rw [map_div₀, map_div₀, map_div₀, hg, hg, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, comapMap_intValuation_eq_intValuation, comapMap_intValuation_eq_intValuation]

theorem subLog_comapMap_eq_subLog (w : NSEq.heightOneSpectrumSectionVariable L) (y : L) : NSEq.subLogValuation (comapMapRingEquivToRingEquiv g w) y
    = NSEq.subLogValuation w (g y) := by
  simp [NSEq.subLogValuation, comapMap_valuation_eq_valuation]

theorem divDef_comapMap_eq_divDef (w : NSEq.heightOneSpectrumSectionVariable L) (q : ℕ) (y : L) : NSEq.divDefValuationLe
    (comapMapRingEquivToRingEquiv g w) q y = NSEq.divDefValuationLe w q (g y) := by
  simp [NSEq.divDefValuationLe, subLog_comapMap_eq_subLog]

theorem liesOver2_comapMap {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q) :
    NSEq.LiesOver2 (comapMapRingEquivToRingEquiv g w) q := by
  refine ⟨hw.1, ?_⟩
  rw [← valuation_lt_one_iff_mem_asIdeal, comapMap_valuation_eq_valuation, map_natCast]
  exact (valuation_lt_one_iff_mem_asIdeal w q).2 hw.2

section Pred2
variable {F : Type} [Field F] [NumberField F]

theorem aux467 (τ : F →ₐ[ℚ] L) {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2
    w q) :
    ∃ P : NSEq.heightOneSpectrumSectionVariable F, ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1 := by
  set f := RingOfIntegers.mapRingHom τ.toRingHom
  have hf : ∀ r : 𝓞 F, τ (algebraMap (𝓞 F) F r) = algebraMap (𝓞 L) L (f r) := fun r => by
    change τ.toRingHom (r : F) = _
    exact (RingOfIntegers.mapRingHom_apply _ r).symm
  have h6 : w.asIdeal.comap f ≠ ⊥ := by
    intro h
    have hq : (q : 𝓞 F) ∈ w.asIdeal.comap f := by
      rw [Ideal.mem_comap, map_natCast]
      exact hw.2
    rw [h, Ideal.mem_bot] at hq
    exact hw.1.ne_zero (by exact_mod_cast hq)
  let P : NSEq.heightOneSpectrumSectionVariable F := ⟨w.asIdeal.comap f, Ideal.comap_isPrime f w.asIdeal, h6⟩
  have aux : ∀ y : F, P.valuation F y ≤ 1 → (P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) := by
    intro y hy
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer (K := F) y hy
    have hd : P.valuation F (algebraMap (𝓞 F) F d) = 1 := (P.valuation_eq_one_iff_notMem).2 d.2
    have hd' : w.valuation L (algebraMap (𝓞 L) L (f d)) = 1 := (w.valuation_eq_one_iff_notMem).2 d.2
    have h1 : P.valuation F y = P.valuation F (algebraMap (𝓞 F) F n) := by
      rw [← hnd, map_mul, hd, mul_one]
    have h2 : w.valuation L (τ y) = w.valuation L (algebraMap (𝓞 L) L (f n)) := by
      rw [← hf, ← hnd, map_mul, map_mul, hf, hd', mul_one]
    rw [h1, h2, P.valuation_lt_one_iff_mem, w.valuation_lt_one_iff_mem]
    rfl
  refine ⟨P, fun y => ?_⟩
  by_cases hy : P.valuation F y ≤ 1
  · exact aux y hy
  have hlt : 1 < P.valuation F y := not_le.1 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hlt
  have hi : P.valuation F y⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hlt)).2 hlt
  have hw' := (aux y⁻¹ hi.le).1 hi
  rw [map_inv₀, map_inv₀] at hw'
  have hτ : τ y ≠ 0 := (map_ne_zero_iff τ τ.toRingHom.injective).2 hy0
  have hgt := (inv_lt_one₀ ((Valuation.pos_iff _).2 hτ)).1 hw'
  exact iff_of_false (not_lt.2 hlt.le) (not_lt.2 hgt.le)

theorem eq_one_iff {K : Type} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {y : K}
    (hy : y ≠ 0) : v y = 1 ↔ ¬ v y < 1 ∧ ¬ v y⁻¹ < 1 := by
  have hpos : 0 < v y := (Valuation.pos_iff v).2 hy
  rw [map_inv₀, inv_lt_one₀ hpos]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

theorem valuation_eq_one_iff_valuation_eq_one {P : NSEq.heightOneSpectrumSectionVariable F} {w : NSEq.heightOneSpectrumSectionVariable L} {τ
    : F →ₐ[ℚ] L}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) {y : F} (hy : y ≠ 0) :
    P.valuation F y = 1 ↔ w.valuation L (τ y) = 1 := by
  rw [eq_one_iff _ hy, eq_one_iff _
    ((map_ne_zero_iff τ τ.toRingHom.injective).2 hy), hP, hP, map_inv₀]

theorem finrank_le_card_algEquiv [IsGalois ℚ L] (τ : F →ₐ[ℚ] L) : Module.finrank ℚ F ≤
    Nat.card (L ≃ₐ[ℚ] L) := by
  rw [IsGalois.card_aut_eq_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (f := τ.toLinearMap) τ.toRingHom.injective

def eqSymmAlgHom {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) where
  toFun i := σ.symm ((γ : L →ₐ[ℚ] L).comp (σ i))
  invFun i := σ.symm ((γ.symm : L →ₐ[ℚ] L).comp (σ i))
  left_inv i := by
    apply σ.injective
    ext y
    simp
  right_inv i := by
    apply σ.injective
    ext y
    simp

theorem eq_eqSymm {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    γ (σ i y) = σ (eqSymmAlgHom σ γ i) y := by
  simp [eqSymmAlgHom]

end Pred2

theorem valuation_eq_one4 {w : NSEq.heightOneSpectrumSectionVariable L} {u : L} {N : ℕ} (hN : N ≠ 0) (hu : u ^ N = 1) :
    w.valuation L u = 1 := by
  have h := congrArg (w.valuation L) hu
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_left hN).1 h

theorem eq245 {w : NSEq.heightOneSpectrumSectionVariable L} {q N : ℕ} {γ : L ≃ₐ[ℚ] L} {ζ : L} (hw :
    NSEq.LiesOver2 w q) (hγ : NSEq.ValuationLeOne w γ)
    (hN : Nat.Coprime q N) (h10 : N ≠ 0) (hζ : ζ ^ N = 1) : γ ζ = ζ := by
  have h11 : ζ ≠ 0 := by
    rintro rfl
    simp [h10] at hζ
  by_contra h6
  set δ := γ ζ / ζ with hδ
  have h14 : δ ^ N = 1 := by
    rw [hδ, div_pow, ← map_pow, hζ, map_one, div_one]
  have hδ1 : δ ≠ 1 := fun h => h6 ((div_eq_one_iff_eq h11).1 h)
  have h15 : w.valuation L (1 - δ) < 1 := by
    have h : 1 - δ = -(γ ζ - ζ) / ζ := by
      rw [hδ]
      field_simp
      ring
    rw [h, map_div₀, Valuation.map_neg, valuation_eq_one4 h10 hζ, div_one]
    exact hγ ζ (valuation_eq_one4 h10 hζ).le
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - δ ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hδ1, h14]
    simp
  have hlt : w.valuation L (N : L) < 1 := by
    rw [hsum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [← mul_neg_geom_sum, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_sum_le _ fun i _ => ?_)) h15
    rw [valuation_eq_one4 h10 (u := δ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, h14, one_pow])]
  exact not_mem_asIdeal hw hN ((valuation_lt_one_iff_mem_asIdeal w N).1 hlt)

def expOneDiv (w : NSEq.heightOneSpectrumSectionVariable L) (q : ℕ) : NNReal := ⟨Real.exp (1 / NSEq.subLogValuation w
    (q : L)), (Real.exp_pos _).le⟩

theorem one_lt_expOne {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q) : 1 <
    expOneDiv w q := by
  rw [← NNReal.coe_lt_coe]
  show (1 : ℝ) < Real.exp (1 / NSEq.subLogValuation w (q : L))
  exact lt_of_eq_of_lt Real.exp_zero.symm
      (Real.exp_lt_exp.2 (div_pos one_pos (by exact_mod_cast zero_lt_lt hw)))

theorem sub_log_adicAbv_oneLt {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q) {y : L}
    (hy : y ≠ 0) :
    -Real.log (w.adicAbv (one_lt_expOne hw) y) = NSEq.divDefValuationLe w q y := by
  have fn94 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show -Real.log ((WithZeroMulInt.toNNReal (ne_zero_of_lt (one_lt_expOne hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ fn94, NNReal.coe_zpow]
  have h1 : (WithZero.unzero fn94).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero fn94]
    rfl
  rw [h1, Real.log_zpow, show ((expOneDiv w q : NNReal) : ℝ) = Real.exp (1 / NSEq.subLogValuation w (q
      : L)) from rfl,
      Real.log_exp]
  simp only [NSEq.divDefValuationLe, NSEq.subLogValuation]
  push_cast
  ring

theorem max_divDef_zero_add {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q) (z : L) :
    max (NSEq.divDefValuationLe w q z) 0 + NSEq.divDefValuationLe w q (1 - z) ≤
        NSEq.maxZeroAdd (NSEq.divDefValuationLe w q) z := by
  unfold NSEq.maxZeroAdd
  rcases le_or_gt 0 (NSEq.divDefValuationLe w q z) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -NSEq.divDefValuationLe w q z ≤ 0)]
    linarith [le_max_left (NSEq.divDefValuationLe w q (1 - z)) 0]
  have h10 : NSEq.subLogValuation w z < 0 := by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonneg (by exact_mod_cast not_lt.1 hc)
        (by exact_mod_cast (zero_lt_lt hw).le)))
  have h1 : w.valuation L (1 - z) = w.valuation L z :=
    Valuation.map_sub_eq_of_lt_right (w.valuation L) (by rw [map_one]; exact one_lt_valuation h10)
  have h2 : NSEq.divDefValuationLe w q (1 - z) = NSEq.divDefValuationLe w q z :=
      by simp [NSEq.divDefValuationLe, NSEq.subLogValuation, h1]
  rw [h2, max_eq_right h.le, max_eq_left (by linarith : 0 ≤ -NSEq.divDefValuationLe w q z)]
  linarith

theorem max_sub_log_norm (φ : L →+* ℂ) (z : L) :
    max (-Real.log ‖φ z‖) 0 + -Real.log ‖φ (1 - z)‖ - Real.log 2 ≤
        NSEq.maxZeroAdd (fun y => -Real.log ‖φ y‖) z := by
  unfold NSEq.maxZeroAdd
  have hab : ‖φ z‖ ≤ 1 + ‖φ (1 - z)‖ := by
    have := norm_sub_le (1 : ℂ) (φ (1 - z))
    simpa [map_sub] using this
  have h10 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : max (Real.log ‖φ z‖) 0 ≤ max (Real.log ‖φ (1 - z)‖) 0 + Real.log 2 := by
    rcases le_or_gt ‖φ z‖ 1 with ha | ha
    · rw [max_eq_right (Real.log_nonpos (norm_nonneg _) ha)]
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    rw [max_eq_left (Real.log_nonneg ha.le)]
    rcases le_or_gt ‖φ (1 - z)‖ 1 with hb | hb
    · have : Real.log ‖φ z‖ ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    · have : Real.log ‖φ z‖ ≤ Real.log (2 * ‖φ (1 - z)‖) :=
          Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith [le_max_left (Real.log ‖φ (1 - z)‖) 0]
  have e1 : max (-Real.log ‖φ (1 - z)‖) 0 =
      max (Real.log ‖φ (1 - z)‖) 0 - Real.log ‖φ (1 - z)‖ := by
    rcases le_total (Real.log ‖φ (1 - z)‖) 0 with hc | hc
    · rw [max_eq_left (by linarith), max_eq_right hc]
      ring
    · rw [max_eq_right (by linarith), max_eq_left hc]
      ring
  rw [e1, neg_neg]
  linarith

def absExistsLiesOver2 (y : L) : Set Nat.Primes := {q | ∃ w : NSEq.heightOneSpectrumSectionVariable L, NSEq.LiesOver2 w q
    ∧ w.valuation L y ≠ 1}

theorem absExists_finite {y : L} (hy : y ≠ 0) : (absExistsLiesOver2 y).Finite := by
  have hsub : absExistsLiesOver2 y ⊆ ⋃ w ∈ HeightOneSpectrum.Support (𝓞 L) y ∪ HeightOneSpectrum.Support
      (𝓞 L) y⁻¹, {q : Nat.Primes | NSEq.LiesOver2 w q} := by
    rintro q ⟨w, hw, fn94⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
    refine ⟨w, ?_, hw⟩
    rcases lt_or_gt_of_ne fn94 with h | h
    · right
      show 1 < w.valuation L y⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
    · exact Or.inl h
  refine Set.Finite.subset (Set.Finite.biUnion ((HeightOneSpectrum.Support.finite _ y).union
    (HeightOneSpectrum.Support.finite _ y⁻¹)) fun w _ => Set.Subsingleton.finite ?_) hsub
  intro q hq q' hq'
  by_contra h6
  have hc : Nat.Coprime q q' := (Nat.coprime_primes q.2 q'.2).2 fun h => h6 (Subtype.ext h)
  exact not_mem_asIdeal hq hc hq'.2

theorem divDef_eq_zero {y : L} {w : NSEq.heightOneSpectrumSectionVariable L} {q : Nat.Primes} (hw :
    NSEq.LiesOver2 w q)
    (hq : q ∉ absExistsLiesOver2 y) :
    NSEq.divDefValuationLe w q y = 0 := by
  by_contra h
  exact hq ⟨w, hw, valuation_ne_one h⟩

def valuationEqOneAndValuation (w : NSEq.heightOneSpectrumSectionVariable L) (y : L) (e : ℕ) : ℝ :=
  if w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 then 1 - 1 / (e : ℝ) else 1

theorem zero_le_valuationEq (w : NSEq.heightOneSpectrumSectionVariable L) (y : L) (e : ℕ) : 0 ≤ valuationEqOneAndValuation w y e := by
  unfold valuationEqOneAndValuation
  split_ifs
  · have : 1 / (e : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h]
      · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
    linarith
  · norm_num

theorem classicalValuation_le_one {d s : ℕ} (ζ : L) (x : Fin d → L) (w : NSEq.heightOneSpectrumSectionVariable L) (H : Fin s
    → NSEq.PermFinCoord d) :
    NSEq.classicalValuationEqOneZero ζ x w H ≤ 1 := by
  unfold NSEq.classicalValuationEqOneZero
  split_ifs <;> norm_num

omit [NumberField L] in
theorem eqEq_ne_zero4 {d s : ℕ} {ζ : L} {x : Fin d → L} {eq53 : Fin d → Fin s → L}
    {H : Fin s → NSEq.PermFinCoord d}
    (tendstoAtTop : NSEq.eqGt ζ x eq53 H ≠ 0) (a : Fin s) : (H a).eqEq16 ζ x ≠ 0 := by
  intro h
  apply tendstoAtTop
  unfold NSEq.eqGt
  exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h]

end NSEqAbsNorm

theorem permFin_eqGt_eq_gt (f3 : NSEq.FieldNumberFieldIsGaloisLiesOver2Imp) (hFI : NSDecidableEqCls.FieldNumberFieldIsGalois4)
    (hIP : NSEq.FieldNumberFieldIsGalois3) (i1 : NSEq.ImpFieldNumberField2)
    (h8 : NSEq.FieldNumberFieldFin2) {L F : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (eq53 : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hgen : NSEq.Pred5 ζ (fun i => σ i x₀) eq53) (h9 : (Matrix.of fun a => eq53 (A a)).det ≠ 0)
    (h10 : d ≤ Nat.card (L ≃ₐ[ℚ] L)) {W : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hW : NSEq.LiesOver2
        W q) (P : Fin d → NSEq.heightOneSpectrumSectionVariable F)
    (hP : ∀ i y, (P i).valuation F y < 1 ↔ W.valuation L (σ i y) < 1) :
    ∃ H : Fin s → NSEq.PermFinCoord d, (NSEq.eqGt ζ
        (fun i => σ i x₀) eq53 H ≠ 0 ∧ (∀ a, (H a).Eq14) ∧
      (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, NSEq.ValuationLeAndValuationLe W γ ∧ NSEq.EqAndEq ζ
          (fun i => σ i x₀) γ π ∧ ∀ a,
      (H a).perm = π)) ∧ ∑ a, (NSEq.maxZeroAdd (NSEq.divDefValuationLe W q) (σ (A a) x₀) -
          valuationEqOneAndValuation W (σ (A a) x₀)
          (NSEq.subLogValuation (P (A a)) (q : F)).toNat) -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + NSEq.divDefValuationLe W q
            (d.factorial : L)) + 1 else 0) -
        NSEq.divDefValuationLe W q (Matrix.of fun a => eq53 (A a)).det ≤
      -NSEq.divDefValuationLe W q (NSEq.eqGt ζ
          (fun i => σ i x₀) eq53 H) - NSEq.classicalValuationEqOneZero ζ (fun i => σ i x₀) W H := by
  by_cases hq : q ≤ Nat.card (L ≃ₐ[ℚ] L)
  · obtain ⟨H, hH, tendstoAtTop, hineq⟩ := h8 L ζ (fun i => σ i x₀) eq53 A
        (W.adicAbv (one_lt_expOne hW)) hgen.ne h9
    refine ⟨H, ⟨tendstoAtTop, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd h (not_lt.2 hq)⟩, ?_⟩
    simp only [hq, ↓reduceIte]
    have x2 : ∑ a, NSEq.maxZeroAdd
        (fun y => -Real.log (W.adicAbv (one_lt_expOne hW) y)) (σ (A a) x₀) =
        ∑ a, NSEq.maxZeroAdd (NSEq.divDefValuationLe W q) (σ (A a) x₀) := Finset.sum_congr
            rfl fun a _ => by
      unfold NSEq.maxZeroAdd
      dsimp only
      rw [sub_log_adicAbv_oneLt hW (hgen.ne _).1, sub_log_adicAbv_oneLt hW (sub_ne_zero.2 (hgen.ne _).2.symm)]
    have hfac : Real.log (W.adicAbv (one_lt_expOne hW) ((d.factorial : ℕ) : L)) =
        -NSEq.divDefValuationLe W q (d.factorial : L) := by
      rw [← sub_log_adicAbv_oneLt hW (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
      ring
    have hD : -Real.log (W.adicAbv (one_lt_expOne hW) (Matrix.of fun a => eq53 (A a)).det) =
        NSEq.divDefValuationLe W q (Matrix.of fun a => eq53 (A a)).det := sub_log_adicAbv_oneLt hW h9
    have hJ' : Real.log (W.adicAbv (one_lt_expOne hW) (NSEq.eqGt ζ
        (fun i => σ i x₀) eq53 H)) =
        -NSEq.divDefValuationLe W q (NSEq.eqGt ζ (fun i => σ i x₀) eq53 H) := by
      rw [← sub_log_adicAbv_oneLt hW tendstoAtTop]
      ring
    rw [x2, hfac, hD, hJ'] at hineq
    have hr : ∑ a, (NSEq.maxZeroAdd (NSEq.divDefValuationLe W q) (σ (A a) x₀) - valuationEqOneAndValuation W (σ
        (A a) x₀)
        (NSEq.subLogValuation (P (A a)) (q : F)).toNat) ≤ ∑ a, NSEq.maxZeroAdd
            (NSEq.divDefValuationLe W q) (σ (A a) x₀) :=
      Finset.sum_le_sum fun a _ => by linarith [zero_le_valuationEq W (σ (A a) x₀)
                                        (NSEq.subLogValuation (P (A a)) (q : F)).toNat]
    linarith [classicalValuation_le_one ζ (fun i => σ i x₀) W H]
  · have h11 : Nat.card (L ≃ₐ[ℚ] L) < q := not_le.1 hq
    obtain ⟨γ, hγ⟩ := f3 L W q hW h11
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hW.1).2 fun h => by
        have := (Nat.Prime.dvd_factorial hW.1).1 h
        omega
    have h14 : NSEq.EqAndEq ζ (fun i => σ i x₀) γ (eqSymmAlgHom σ γ) :=
      ⟨eq245 hW hγ.1 hcop d.factorial_ne_zero hgen.prim.pow_eq_one, fun i =>
          eq_eqSymm σ γ i x₀⟩
    have h15 : ∀ i, NSEq.LiesOver2 (P i) q := fun i =>
        ⟨hW.1, (valuation_lt_one_iff_mem_asIdeal (P i) q).1 ((hP i q).2 (by
      rw [map_natCast]
      exact (valuation_lt_one_iff_mem_asIdeal W q).2 hW.2))⟩
    have he : ∀ i, 0 < (NSEq.subLogValuation (P i) (q : F)).toNat ∧ (γ ^ (NSEq.subLogValuation (P i)
        (q : F)).toNat) (σ i x₀) =
        σ i x₀ := fun i =>
      ⟨by have := zero_lt_lt (h15 i); omega, hIP L F (σ i) W (P i) q γ hW hγ (hP i) x₀⟩
    obtain ⟨H, hH, tendstoAtTop, hineq⟩ := i1 hFI L ζ (fun i => σ i x₀) eq53 A W q γ (eqSymmAlgHom σ γ)
      (fun i => (NSEq.subLogValuation (P i) (q : F)).toNat) hgen hW
          (lt_of_le_of_lt h10 h11) hγ h14 he h9
    refine ⟨H, ⟨tendstoAtTop, fun a => (hH a).2, fun h => absurd h hq, fun _ =>
        ⟨γ, eqSymmAlgHom σ γ, hγ, h14, fun a => (hH a).1⟩⟩, ?_⟩
    simp only [hq, ↓reduceIte, valuationEqOneAndValuation]
    linarith

theorem permFin_eqGt_ne_zero (h8 : NSEq.FieldNumberFieldFin2) {L : Type} [Field L] [NumberField L] {d s : ℕ} (ζ :
    L)
    (x : Fin d → L)
    (eq53 : Fin d → Fin s → L) (A : Fin s → Fin d) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (h9 : (Matrix.of fun a => eq53 (A a)).det ≠ 0) (φ : L →+* ℂ) :
    ∃ H : Fin s → NSEq.PermFinCoord d, (NSEq.eqGt ζ x eq53 H ≠ 0 ∧ ∀ a, (H a).perm = 1 ∧ (H
        a).Eq14) ∧
      ∑ a, NSEq.maxZeroAdd (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
        (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => eq53 (A a)).det‖ ≤
            Real.log ‖φ (NSEq.eqGt ζ x eq53 H)‖ := by
  obtain ⟨H, hH, tendstoAtTop, hineq⟩ := h8 L ζ x eq53 A (NumberField.place φ) hx h9
  refine ⟨H, ⟨tendstoAtTop, hH⟩, ?_⟩
  simp only [NumberField.place_apply, map_natCast, Complex.norm_natCast] at hineq
  linarith

end NSAbsExistsLies
end ExplicitBounds2.NS393.NSEqAbsNorm
