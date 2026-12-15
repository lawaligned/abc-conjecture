import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

section

noncomputable section

namespace ExplicitBounds2.NSEqAbsNorm

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

def ringCharAsIdealTheorem (w : FinitePlace F) : ℕ := ringChar (𝓞 F ⧸ w.maximalIdeal.asIdeal)

theorem mem_asIdeal_iff_ringChar (w : FinitePlace F) (n : ℕ) :
    (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal ↔ ringCharAsIdealTheorem w ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.spec _ n

private theorem ringChar_dvd_absNorm_asIdeal (w : FinitePlace F) :
    ringCharAsIdealTheorem w ∣ Ideal.absNorm w.maximalIdeal.asIdeal :=
  (mem_asIdeal_iff_ringChar w _).1 (Ideal.absNorm_mem _)

private theorem one_lt_absNorm_asIdeal (w : FinitePlace F) : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem ringChar_prime (w : FinitePlace F) : (ringCharAsIdealTheorem w).Prime := by
  have := w.maximalIdeal.isPrime
  refine (CharP.char_is_prime_or_zero (𝓞 F ⧸ w.maximalIdeal.asIdeal) _).resolve_right fun h ↦ ?_
  have := ringChar_dvd_absNorm_asIdeal w
  rw [ringCharAsIdealTheorem, h, zero_dvd_iff] at this
  exact (one_lt_absNorm_asIdeal w).ne_bot this

private theorem ringChar_le_absNorm_asIdeal (w : FinitePlace F) :
    ringCharAsIdealTheorem w ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  Nat.le_of_dvd (zero_lt_one.trans (one_lt_absNorm_asIdeal w)) (ringChar_dvd_absNorm_asIdeal w)

private theorem ringChar_mem_asIdeal (w : FinitePlace F) :
    ((ringCharAsIdealTheorem w : ℕ) : 𝓞 F) ∈ w.maximalIdeal.asIdeal :=
  (mem_asIdeal_iff_ringChar w _).2 dvd_rfl

theorem multiplicity_asIdeal_span_ringChar (w : FinitePlace F) :
    multiplicity w.maximalIdeal.asIdeal (Ideal.span {((ringCharAsIdealTheorem w : ℕ) : 𝓞 F)}) =
      w.maximalIdeal.asIdeal.ramificationIdx ℤ := by
  have := w.maximalIdeal.isPrime
  have hq : Prime (ringCharAsIdealTheorem w : ℤ) := Nat.prime_iff_prime_int.mp (ringChar_prime w)
  have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(ringCharAsIdealTheorem w : ℤ)}) :=
    (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top hq).mpr
      (by simpa using ringChar_mem_asIdeal w)
  have h8 : (Ideal.span {(ringCharAsIdealTheorem w : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span {((ringCharAsIdealTheorem w : ℕ) : 𝓞 F)} := by
    simp [Ideal.map_span]
  have h6 : (Ideal.span {(ringCharAsIdealTheorem w : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [h8, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (ringChar_prime w).ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ h6, h8]

private theorem mul_absNorm_asIdeal_pow (w : FinitePlace F) {n : ℕ} (hn : n ≠ 0) :
    w (n : F) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {(n : 𝓞 F)}) = 1 := by
  simpa using FinitePlace.apply_mul_absNorm_pow_eq_one w (x := (n : 𝓞 F)) (Nat.cast_ne_zero.mpr hn)

theorem ringChar_eq_absNorm_asIdeal (w : FinitePlace F) :
    w (ringCharAsIdealTheorem w : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      w.maximalIdeal.asIdeal.ramificationIdx ℤ)⁻¹ := by
  have h := mul_absNorm_asIdeal_pow w (ringChar_prime w).ne_zero
  rw [multiplicity_asIdeal_span_ringChar] at h
  exact eq_inv_of_mul_eq_one_left h

theorem eq_absNorm_asIdeal_pow_of_le_absNorm (F : Type) [Field F] [NumberField F]
    (w : FinitePlace F) :
    2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
      ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e) := by
  refine ⟨one_lt_absNorm_asIdeal w, fun x hx ↦ ?_⟩
  have fn94 : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero fn94).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ fn94, NNReal.coe_zpow, NNReal.coe_natCast]

theorem sum_mem_sub_log (F : Type) [Field F] [NumberField F] :
    ∃ q : FinitePlace F → ℕ,
    (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
      (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
      (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
    ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 →
      ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m := by
  refine ⟨ringCharAsIdealTheorem, fun w ↦ ⟨ringChar_prime w, ringChar_le_absNorm_asIdeal w, ?_, ?_, ?_⟩, ?_⟩
  · have := w.maximalIdeal.isPrime
    rw [ringChar_eq_absNorm_asIdeal]
    have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := mod_cast (one_lt_absNorm_asIdeal w).le
    refine inv_anti₀ (mod_cast (ringChar_prime w).pos) ?_
    calc (ringCharAsIdealTheorem w : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
          mod_cast ringChar_le_absNorm_asIdeal w
      _ ≤ _ := le_self_pow₀ hN (Ideal.ramificationIdx_pos _ ℤ).ne'
  · intro q' hq' h6
    have hnot : (q' : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
      rw [mem_asIdeal_iff_ringChar]
      exact fun hd ↦ h6 ((Nat.prime_dvd_prime_iff_eq (ringChar_prime w) hq').mp hd).symm
    have h := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) _).mpr hnot
    rw [FinitePlace.norm_embedding_eq] at h
    simpa using h
  · intro hd
    have := w.maximalIdeal.isPrime
    have hq : Prime (ringCharAsIdealTheorem w : ℤ) := Nat.prime_iff_prime_int.mp (ringChar_prime w)
    have : Algebra.IsUnramifiedAt ℤ w.maximalIdeal.asIdeal :=
      (not_dvd_discr_iff_forall_mem F (𝓞 F) hq).mp hd _ inferInstance
        (by simpa using ringChar_mem_asIdeal w)
    rw [ringChar_eq_absNorm_asIdeal, Ideal.ramificationIdx_eq_one w.maximalIdeal.asIdeal ℤ, pow_one]
  · intro m S hm
    classical
    have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hle (w : FinitePlace F) : w (m : F) ≤ 1 := by
      have h := FinitePlace.norm_le_one (K := F) w.maximalIdeal (m : 𝓞 F)
      rwa [map_natCast, FinitePlace.norm_embedding_eq] at h
    have hpos (w : FinitePlace F) : 0 < w (m : F) := FinitePlace.pos_iff.mpr hm0
    set U := S ∪ (FinitePlace.hasFiniteMulSupport hm0).toFinset
    have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F ↦ w (m : F))
      (s := U) fun w hw ↦
        Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw))
    have hn : Algebra.norm ℚ (m : F) = (m : ℚ) ^ finrank ℚ F := by
      rw [← map_natCast (algebraMap ℚ F) m, Algebra.norm_algebraMap]
    rw [FinitePlace.prod_eq_inv_abs_norm hm0, hn, abs_of_nonneg (by positivity)] at hp
    have hsum : ∑ w ∈ U, -Real.log (w (m : F)) = finrank ℚ F * Real.log m := by
      rw [Finset.sum_neg_distrib, ← Real.log_prod fun w _ ↦ (hpos w).ne', ← hp]
      push_cast
      rw [Real.log_inv, Real.log_pow, neg_neg]
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun w _ _ ↦ neg_nonneg.mpr (Real.log_nonpos (hpos w).le (hle w))

end ExplicitBounds2.NSEqAbsNorm
