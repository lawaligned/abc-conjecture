import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa2
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Height

theorem add_mul_of_prod_infinitePlace {K : Type} [Field K] [NumberField K]
    (G : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, G w ^ w.mult = ∏ φ : K →+* ℂ, G (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => G (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => G w) (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem relativeLogHeight2_zero_fin_imp {K : Type} [Field K] [NumberField K] (n : ℕ) : relativeLogHeight2 (0 : Fin n → K) = 0 := by
  have h : ∀ w : InfinitePlace K, infiniteNorm2 w (0 : Fin n → K) = 0 := fun w => by simp [infiniteNorm2]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [relativeLogHeight2, Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h, zero_pow w.mult_ne_zero]),
    zero_mul]

theorem relativeLogHeight2_eq_mulHeight {K : Type} [Field K] [NumberField K] {n : ℕ} {x : Fin n → K}
    (hx : x ≠ 0) : relativeLogHeight2 x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

section Extension

variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]

open scoped Classical in
theorem filter_ringHom_eq_gt (ψ : F →+* ℂ) :
    (Finset.univ.filter fun φ : M →+* ℂ => φ.comp (algebraMap F M) = ψ).card =
      Module.finrank F M := by
  classical
  let _ : Algebra F ℂ := ψ.toAlgebra
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  rw [← AlgHom.natCard_of_splits F M ℂ (fun _ => IsAlgClosed.splits _), ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun φ =>
        { toRingHom := φ.1
          commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.mp φ.2).2 r }
      invFun := fun f => ⟨(f : M →+* ℂ), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        RingHom.ext fun r => f.commutes r⟩⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }

theorem prod_infinitePlace_infiniteNorm2_eq {n : ℕ} (x : Fin n → F) :
    ∏ w : InfinitePlace M, infiniteNorm2 w (fun i => algebraMap F M (x i)) ^ w.mult =
      (∏ v : InfinitePlace F, infiniteNorm2 v x ^ v.mult) ^ Module.finrank F M := by
  classical
  rw [add_mul_of_prod_infinitePlace, add_mul_of_prod_infinitePlace, ← Finset.prod_pow]
  have hG : ∀ φ : M →+* ℂ, infiniteNorm2 (InfinitePlace.mk φ) (fun i => algebraMap F M (x i)) =
      infiniteNorm2 (InfinitePlace.mk (φ.comp (algebraMap F M))) x := fun φ => by
    simp only [infiniteNorm2, InfinitePlace.apply, RingHom.comp_apply]
  simp_rw [hG]
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : M →+* ℂ => φ.comp (algebraMap F M))
    (fun φ => infiniteNorm2 (InfinitePlace.mk (φ.comp (algebraMap F M))) x)]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => infiniteNorm2 (InfinitePlace.mk ψ) x)
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  convert filter_ringHom_eq_gt (M := M) ψ

theorem prod_finitePlace_iSup_algebraMap {n : ℕ} (y : Fin n → 𝓞 F) (hy : y ≠ 0) :
    ∏ᶠ w : FinitePlace M, ⨆ i, w (algebraMap F M (y i : F)) =
      (∏ᶠ v : FinitePlace F, ⨆ i, v (y i : F)) ^ Module.finrank F M := by
  have hz : (fun i => algebraMap (𝓞 F) (𝓞 M) (y i)) ≠ 0 := by
    intro h
    apply hy
    funext i
    exact RingOfIntegers.algebraMap.injective F M (by simpa using congr_fun h i)
  have hF := absNorm_mul_finprod_finitePlace_eq_one hy
  have hM := absNorm_mul_finprod_finitePlace_eq_one hz
  have h6 : Ideal.span (Set.range fun i => algebraMap (𝓞 F) (𝓞 M) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 F) (𝓞 M)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [h6, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M) M] at hM
  push_cast at hM
  have h8 := eq_inv_of_mul_eq_one_right hF
  have h9 := eq_inv_of_mul_eq_one_right hM
  rw [← inv_pow, ← h8] at h9
  exact h9

theorem mulHeight_eq_gt_algebraMap {n : ℕ} (x : Fin n → F) :
    mulHeight (fun i => algebraMap F M (x i)) = mulHeight x ^ Module.finrank F M := by
  classical
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i => algebraMap F M ((0 : Fin n → F) i)) = 0 := funext fun i => by simp
    rw [h0, mulHeight_zero, mulHeight_zero, one_pow]
  have halg : ∀ a : F, IsAlgebraic ℤ a := fun a =>
    IsFractionRing.isAlgebraic_iff ℤ _ _ |>.mpr (.of_finite ℚ a)
  set N : ℕ := ∏ i, Algebra.natDenominator (x i)
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (halg (x i)).natDenominator_ne_zero
  have hint : ∀ i, IsIntegral ℤ (N • x i) := fun i =>
    Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let y : Fin n → 𝓞 F := fun i => ⟨N • x i, hint i⟩
  have hy : ∀ i, (y i : F) = (N : F) * x i := fun i => by
    simp [y, nsmul_eq_mul]
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hNM : (N : M) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hyx : (fun i => (y i : F)) = (N : F) • x := funext fun i => by simp [hy i]
  have h6 : (fun i => algebraMap F M (y i : F)) = (N : M) • fun i => algebraMap F M (x i) :=
    funext fun i => by simp [hy i]
  have hy0 : (fun i => (y i : F)) ≠ 0 := by
    rw [hyx]
    exact smul_ne_zero hNF hx
  have h8 : (fun i => algebraMap F M (y i : F)) ≠ 0 := by
    rw [h6]
    refine smul_ne_zero hNM fun h => hx (funext fun i => ?_)
    exact (algebraMap F M).injective (by simpa using congr_fun h i)
  have h9 : y ≠ 0 := fun h => hy0 (by rw [h]; rfl)
  rw [← mulHeight_smul_eq_mulHeight x hNF, ← hyx,
    ← mulHeight_smul_eq_mulHeight (fun i => algebraMap F M (x i)) hNM, ← h6,
    NumberField.mulHeight_eq hy0, NumberField.mulHeight_eq h8, mul_pow,
    ← prod_finitePlace_iSup_algebraMap y h9]
  congr 1
  exact prod_infinitePlace_infiniteNorm2_eq (fun i => (y i : F))

theorem relativeLogHeight2_eq_gt_algebraMap {n : ℕ} (x : Fin n → F) :
    relativeLogHeight2 (fun i => algebraMap F M (x i)) = relativeLogHeight2 x ^ Module.finrank F M := by
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun i => algebraMap F M ((0 : Fin n → F) i)) = 0 := funext fun i => by simp
    rw [h0, relativeLogHeight2_zero_fin_imp, relativeLogHeight2_zero_fin_imp, zero_pow Module.finrank_pos.ne']
  have hx' : (fun i => algebraMap F M (x i)) ≠ 0 := fun h =>
    hx (funext fun i => (algebraMap F M).injective (by simpa using congr_fun h i))
  rw [relativeLogHeight2_eq_mulHeight hx, relativeLogHeight2_eq_mulHeight hx', mulHeight_eq_gt_algebraMap]

theorem affineHeight2_eq_gt_algebraMap {n : ℕ} (x : Fin n → F) :
    affineHeight2 (fun i => algebraMap F M (x i)) = affineHeight2 x := by
  have _ : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  have hk : (0 : ℝ) < Module.finrank F M := Nat.cast_pos.mpr Module.finrank_pos
  rw [affineHeight2, affineHeight2, relativeLogHeight2_eq_gt_algebraMap, Real.log_pow, ← Module.finrank_mul_finrank ℚ F M]
  push_cast
  rw [mul_comm (Module.finrank ℚ F : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'

end Extension

theorem fieldNumber57 : FieldNumberFieldFieldNumberFieldRingHom := by
  intro F M _ _ _ _ ι n x
  let _ : Algebra F M := ι.toAlgebra
  exact affineHeight2_eq_gt_algebraMap (M := M) x

theorem fieldNumber40 : FieldNumberFieldEquiv := fun M _ _ g n x =>
  fieldNumber57 M M (g : M →+* M) n x

end ExplicitBounds2.SubspaceTheorem2
