import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa2
import Mathlib.NumberTheory.Height.NumberField
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

variable {M : Type} [Field M] [NumberField M]

private theorem relativeLogHeight2_eq_mulHeight3 {n : ℕ} {x : Fin n → M} (hx : x ≠ 0) :
    relativeLogHeight2 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

private theorem ne_zero_and_isIntegral {n : ℕ} (y : Fin n → M) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ i, IsIntegral ℤ ((c : M) * y i) := by
  have h6 : ∀ i, IsAlgebraic ℤ (y i) := fun i =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr (.of_finite ℚ (y i))
  refine ⟨∏ i, Algebra.natDenominator (y i),
    Finset.prod_ne_zero_iff.mpr fun i _ => (h6 i).natDenominator_ne_zero, fun i => ?_⟩
  rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

omit [NumberField M] in
private theorem eq124 (w : InfinitePlace M) (c : ℕ) : w (c : M) = c := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem ne_zero_and_isIntegral_mul_and {n : ℕ} (y : Fin n → M) (j : Fin n) (hj : y j = 1) :
    ∃ m : ℕ, m ≠ 0 ∧ (∀ i, IsIntegral ℤ ((m : M) * y i)) ∧
      relativeLogHeight2 y = (m : ℝ) * ∏ w : InfinitePlace M, infiniteNorm2 w y ^ w.mult := by
  obtain ⟨c, hc0, hc⟩ := ne_zero_and_isIntegral y
  have hcM : (c : M) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  let a : Fin n → 𝓞 M := fun i => ⟨(c : M) * y i, hc i⟩
  have ha : ∀ i, algebraMap (𝓞 M) M (a i) = (c : M) * y i := fun i => rfl
  have haj : a j = (c : 𝓞 M) := RingOfIntegers.ext (by simp [a, hj])
  have h6 : Ideal.span {(c : 𝓞 M)} ≤ Ideal.span (Set.range a) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (haj ▸ Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.mpr h6
  have hB0 : Ideal.absNorm B ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff.mp h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact hc0 (by exact_mod_cast hB)
  refine ⟨Ideal.absNorm B, hB0, fun i => ?_, ?_⟩
  · have hmem : a i * (Ideal.absNorm B : 𝓞 M) ∈ Ideal.span {(c : 𝓞 M)} :=
      by rw [hB]; exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (Ideal.absNorm_mem B)
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
    have h8 : algebraMap (𝓞 M) M t * c = (c : M) * y i * (Ideal.absNorm B : ℕ) := by
      have := congrArg (algebraMap (𝓞 M) M) ht
      simpa only [map_mul, map_natCast, ha] using this
    have h9 : ((Ideal.absNorm B : ℕ) : M) * y i = algebraMap (𝓞 M) M t :=
      mul_right_cancel₀ hcM (by rw [h8]; ring)
    rw [h9]
    exact RingOfIntegers.isIntegral_coe t
  · have hya : (fun i => algebraMap (𝓞 M) M (a i)) = (c : M) • y := funext fun i => ha i
    have hy0 : y ≠ 0 := fun h => one_ne_zero (hj ▸ congrFun h j)
    have h10 : (fun i => algebraMap (𝓞 M) M (a i)) ≠ 0 := by
      rw [hya]; exact smul_ne_zero hcM hy0
    have ha0 : a ≠ 0 := fun h => h10 (funext fun i => by simp [h])
    have hN := NumberField.absNorm_mul_finprod_finitePlace_eq_one ha0
    have h11 : ((Ideal.absNorm (Ideal.span (Set.range a)) : ℕ) : ℝ) * (Ideal.absNorm B : ℕ) =
        (c : ℝ) ^ Module.finrank ℚ M := by
      rw [← Nat.cast_mul, ← map_mul Ideal.absNorm, ← hB, Ideal.absNorm_span_natCast,
        RingOfIntegers.rank, Nat.cast_pow]
    have h1 : relativeLogHeight2 y = relativeLogHeight2 (fun i => algebraMap (𝓞 M) M (a i)) := by
      rw [relativeLogHeight2_eq_mulHeight3 hy0, relativeLogHeight2_eq_mulHeight3 h10, hya,
        Height.mulHeight_smul_eq_mulHeight _ hcM]
    have h3 : ∏ w : InfinitePlace M, infiniteNorm2 w (fun i => algebraMap (𝓞 M) M (a i)) ^ w.mult =
        (c : ℝ) ^ Module.finrank ℚ M * ∏ w : InfinitePlace M, infiniteNorm2 w y ^ w.mult := by
      have hw : ∀ w : InfinitePlace M, infiniteNorm2 w (fun i => algebraMap (𝓞 M) M (a
          i)) = c * infiniteNorm2 w y := by
        intro w
        simp only [infiniteNorm2, ha, map_mul, eq124]
        exact (Real.mul_iSup_of_nonneg (Nat.cast_nonneg c) _).symm
      simp only [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        InfinitePlace.sum_mult_eq]
    have h2 : relativeLogHeight2 (fun i => algebraMap (𝓞 M) M (a i)) =
        (∏ w : InfinitePlace M, infiniteNorm2 w (fun i => algebraMap (𝓞 M) M (a i)) ^ w.mult) *
          ∏ᶠ v : FinitePlace M, ⨆ i, v (algebraMap (𝓞 M) M (a i)) := rfl
    rw [h1, h2, h3]
    linear_combination (∏ w : InfinitePlace M, infiniteNorm2 w y ^ w.mult) * ((Ideal.absNorm B : ℕ) :
        ℝ) * hN -
      (∏ w : InfinitePlace M, infiniteNorm2 w y ^ w.mult) *
        (∏ᶠ v : FinitePlace M, ⨆ i, v (algebraMap (𝓞 M) M (a i))) * h11

theorem fieldNumber15 : FieldNumberFieldFinImpFin := by
  intro M _ _ n x y hy hyx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have hj0 : y j ≠ 0 := hj
  obtain ⟨y', hy'⟩ : ∃ y' : Fin n → M, y' = (y j)⁻¹ • y := ⟨_, rfl⟩
  have h6 : y' j = 1 := by rw [hy']; simp [hj0]
  obtain ⟨m, hm0, hint, hH⟩ := ne_zero_and_isIntegral_mul_and y' j h6
  have hz : ∀ i, ∃ k : ℤ, (k : ℚ) = Algebra.trace ℚ M ((m : M) * y' i) := fun i => by
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) (F
        := M) (hint i))
    exact ⟨k, by simpa using hk⟩
  choose z hz using hz
  have h8 : 0 < Module.finrank ℚ M := Module.finrank_pos
  have h9 : (z j : ℚ) = (Module.finrank ℚ M : ℚ) * m := by
    rw [hz j, h6, mul_one, ← map_natCast (algebraMap ℚ M) m, Algebra.trace_algebraMap,
      nsmul_eq_mul]
  have h10 : z j ≠ 0 := by
    intro h
    have hpos : (0 : ℚ) < z j := by
      rw [h9]
      exact mul_pos (Nat.cast_pos.mpr h8) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
    rw [h, Int.cast_zero] at hpos
    exact lt_irrefl _ hpos
  have hsum : ∑ i, (x i : ℚ) • ((m : M) * y' i) = 0 := by
    have hs : ∑ i, (x i : ℚ) • ((m : M) * y' i) =
        (m : M) * (y j)⁻¹ * (y ⬝ᵥ fun i => (x i : M)) := by
      simp only [dotProduct, Finset.mul_sum, Rat.smul_def, Rat.cast_intCast, hy', Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, hyx, mul_zero]
  have h11 : z ⬝ᵥ x = 0 := by
    have h : ((z ⬝ᵥ x : ℤ) : ℚ) = 0 := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, hz]
      calc ∑ i, Algebra.trace ℚ M ((m : M) * y' i) * (x i : ℚ)
          = Algebra.trace ℚ M (∑ i, (x i : ℚ) • ((m : M) * y' i)) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
        _ = 0 := by rw [hsum, map_zero]
    exact_mod_cast h
  have h14 : y' ≠ 0 := fun h => one_ne_zero (h6 ▸ congrFun h j)
  have hrel : relativeLogHeight2 y' = relativeLogHeight2 y := by
    rw [relativeLogHeight2_eq_mulHeight3 h14, relativeLogHeight2_eq_mulHeight3 hy, hy',
      Height.mulHeight_smul_eq_mulHeight _ (inv_ne_zero hj0)]
  have h15 : ∀ w : InfinitePlace M, 1 ≤ infiniteNorm2 w y' := fun w => by
    have hle : w (y' j) ≤ infiniteNorm2 w y' := by
      unfold infiniteNorm2
      exact le_ciSup (Finite.bddAbove_range fun i => w (y' i)) j
    rwa [h6, map_one] at hle
  have hA : ∀ w : InfinitePlace M, infiniteNorm2 w y' ≤ ∏ u : InfinitePlace M, infiniteNorm2 u y' ^ u.mult :=
    fun w => by
      classical
      calc infiniteNorm2 w y' ≤ infiniteNorm2 w y' ^ w.mult := le_self_pow₀ (h15 w) w.mult_ne_zero
        _ ≤ ∏ u : InfinitePlace M, infiniteNorm2 u y' ^ u.mult := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
          exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (h15 w)) _)
            (Finset.one_le_prod₀ fun u _ => one_le_pow₀ (h15 u))
  have hbound : ∀ i, |(z i : ℝ)| ≤ (Module.finrank ℚ M : ℝ) * relativeLogHeight2 y := fun i => by
    have hC : ((z i : ℤ) : ℂ) = ∑ σ : M →ₐ[ℚ] ℂ, σ ((m : M) * y' i) := by
      rw [← trace_eq_sum_embeddings (E := ℂ), ← hz i]
      simp
    have hσ : ∀ σ : M →ₐ[ℚ] ℂ,
        ‖σ ((m : M) * y' i)‖ ≤ (m : ℝ) * ∏ u : InfinitePlace M, infiniteNorm2 u y' ^ u.mult := fun σ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      gcongr
      calc ‖σ (y' i)‖ = (InfinitePlace.mk σ.toRingHom) (y' i) := rfl
        _ ≤ infiniteNorm2 (InfinitePlace.mk σ.toRingHom) y' := by
          unfold infiniteNorm2
          exact le_ciSup (Finite.bddAbove_range fun k => (InfinitePlace.mk σ.toRingHom) (y' k)) i
        _ ≤ _ := hA _
    rw [← Complex.norm_intCast, hC]
    calc ‖∑ σ : M →ₐ[ℚ] ℂ, σ ((m : M) * y' i)‖ ≤ ∑ σ : M →ₐ[ℚ] ℂ, ‖σ ((m : M) * y' i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : M →ₐ[ℚ] ℂ, (m : ℝ) * ∏ u : InfinitePlace M, infiniteNorm2 u y' ^ u.mult :=
          Finset.sum_le_sum fun σ _ => hσ σ
      _ = (Module.finrank ℚ M : ℝ) * relativeLogHeight2 y := by
          rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul, ← hrel, hH]
  have h16 : iSupFinAbs z ≤ (Module.finrank ℚ M : ℝ) * relativeLogHeight2 y := by
    have : Nonempty (Fin n) := ⟨j⟩
    unfold iSupFinAbs
    exact ciSup_le hbound
  have h17 : 0 < iSupFinAbs z := by
    unfold iSupFinAbs
    exact lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr h10)) (le_ciSup
        (Finite.bddAbove_range fun i => |(z i : ℝ)|) j)
  have h18 : 0 < relativeLogHeight2 y := by
    rw [relativeLogHeight2_eq_mulHeight3 hy]
    exact Height.mulHeight_pos _
  have hd : (0 : ℝ) < Module.finrank ℚ M := Nat.cast_pos.mpr h8
  refine ⟨z, fun h => h10 (congrFun h j), h11, ?_⟩
  calc Real.log (iSupFinAbs z) ≤ Real.log ((Module.finrank ℚ M : ℝ) * relativeLogHeight2 y) :=
        Real.log_le_log h17 h16
    _ = (Module.finrank ℚ M : ℝ) * affineHeight2 y + Real.log (Module.finrank ℚ M) := by
        rw [Real.log_mul hd.ne' h18.ne', affineHeight2, mul_div_cancel₀ _ hd.ne', add_comm]

end ExplicitBounds2.SubspaceTheorem2
