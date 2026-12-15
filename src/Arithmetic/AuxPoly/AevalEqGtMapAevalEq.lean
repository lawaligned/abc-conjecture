import Arithmetic.AuxPoly.MemSupportWeight

open MvPolynomial
noncomputable section
namespace Arithmetic2.AuxPoly

variable {σ φ K : Type} [Field K] (f : φ ↪ σ)

abbrev FractionRingMvPolynomialDiv (f : φ ↪ σ) (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial {s : σ // s ∉ Set.range f} K)

def aevalEqGtMemRange : MvPolynomial σ K →ₐ[K] MvPolynomial φ (FractionRingMvPolynomialDiv f K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h)
    else C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩))

theorem aevalEq_eq (v : φ) : aevalEqGtMemRange f (K := K) (X (f v)) = X v := by
  have h : f v ∈ Set.range f := ⟨v, rfl⟩
  rw [aevalEqGtMemRange, aeval_X, dite_eq_left h]
  exact congrArg X (f.injective (Classical.choose_spec h))

private theorem aevalEq_eq_algebraMap_mvPolynomial {s : σ} (h : s ∉ Set.range f) :
    aevalEqGtMemRange f (K := K) (X s) = C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩)) := by
  rw [aevalEqGtMemRange, aeval_X, dite_eq_right h]

private theorem algebraMap_mvPolynomial_div_not_mem (r : K) :
    algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (FractionRingMvPolynomialDiv f K) (C r) =
      algebraMap K (FractionRingMvPolynomialDiv f K) r := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial {s : σ // s ∉ Set.range f} K) (FractionRingMvPolynomialDiv f K),
    MvPolynomial.algebraMap_eq]

private def aevalEqGt :
    MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h) else C (X ⟨s, h⟩)

private def eval₂HomRenameToRingHom :
    MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) →+* MvPolynomial σ K :=
  eval₂Hom (rename Subtype.val).toRingHom fun v => X (f v)

private theorem eval₂HomRenameToRingHom_aevalEq_eq (p : MvPolynomial σ K) : eval₂HomRenameToRingHom f (aevalEqGt f p) = p := by
  have key : (eval₂HomRenameToRingHom f).comp (aevalEqGt f (K := K)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [aevalEqGt, eval₂HomRenameToRingHom, MvPolynomial.algebraMap_eq]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aevalEqGt, aeval_X, dite_eq_left h, eval₂HomRenameToRingHom, eval₂Hom_X', RingHom.id_apply]
        exact congrArg X (Classical.choose_spec h)
      · simp [aevalEqGt, aeval_X, dite_eq_right h, eval₂HomRenameToRingHom]
  exact DFunLike.congr_fun key p

private theorem aevalEq_eq_map_algebraMap (p : MvPolynomial σ K) :
    aevalEqGtMemRange f p = MvPolynomial.map (algebraMap _ (FractionRingMvPolynomialDiv f K)) (aevalEqGt f p) := by
  have key : (aevalEqGtMemRange f (K := K)).toRingHom =
      (MvPolynomial.map (algebraMap _ (FractionRingMvPolynomialDiv f K))).comp (aevalEqGt f (K := K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.algebraMap_eq, algebraMap_mvPolynomial_div_not_mem]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp [aevalEqGtMemRange, aevalEqGt, aeval_X, dite_eq_left h]
      · simp [aevalEqGtMemRange, aevalEqGt, aeval_X, dite_eq_right h]
  exact DFunLike.congr_fun key p

theorem injective_aevalEq_eq : Function.Injective (aevalEqGtMemRange f (K := K)) := by
  intro p q h
  rw [aevalEq_eq_map_algebraMap, aevalEq_eq_map_algebraMap] at h
  have h' := MvPolynomial.map_injective _
    (IsFractionRing.injective (MvPolynomial {s : σ // s ∉ Set.range f} K) (FractionRingMvPolynomialDiv f K)) h
  rw [← eval₂HomRenameToRingHom_aevalEq_eq f p, ← eval₂HomRenameToRingHom_aevalEq_eq f q, h']

private theorem aevalEq_rename_eq_algebraMap (q : MvPolynomial {s : σ // s ∉ Set.range f} K) :
    aevalEqGtMemRange f (rename Subtype.val q) = C (algebraMap _ (FractionRingMvPolynomialDiv f K) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [aevalEqGtMemRange, MvPolynomial.algebraMap_eq, algebraMap_mvPolynomial_div_not_mem]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, rename_X, aevalEq_eq_algebraMap_mvPolynomial f s.2]

theorem isUnit_aevalEq {R : MvPolynomial σ K} (hR : R ≠ 0) (hs : R ∈ supported K (Set.range f)ᶜ) :
    IsUnit (aevalEqGtMemRange f R) := by
  rw [supported_eq_range_rename] at hs
  obtain ⟨q, rfl⟩ : ∃ q : MvPolynomial {s : σ // s ∉ Set.range f} K, rename Subtype.val q = R :=
    (AlgHom.mem_range _).mp hs
  have hq : q ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  have h0 : algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (FractionRingMvPolynomialDiv f K) q ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (FractionRingMvPolynomialDiv f K))]
    exact (IsFractionRing.injective _ _).ne hq
  rw [aevalEq_rename_eq_algebraMap f q]
  exact (isUnit_iff_ne_zero.mpr h0).map C

def aevalEqGtMapAevalEq (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) :
    MvPolynomial φ (FractionRingMvPolynomialDiv f K) →ₐ[FractionRingMvPolynomialDiv f K] MvPolynomial φ (MvPolynomial φ (FractionRingMvPolynomialDiv f K)) :=
  aeval fun v => MvPolynomial.map (aevalEqGtMemRange f (K := K)).toRingHom (τ (X (f v)))

theorem aevalEq_eq_map_aevalEq (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (hτ : ∀ v ∉ Set.range f, τ (X v) = C (X v)) (Q : MvPolynomial σ K) :
    aevalEqGtMapAevalEq f τ (aevalEqGtMemRange f Q) = MvPolynomial.map (aevalEqGtMemRange f (K := K)).toRingHom (τ Q) := by
  have key : (aevalEqGtMapAevalEq f τ).toRingHom.comp (aevalEqGtMemRange f (K := K)).toRingHom =
      (MvPolynomial.map (aevalEqGtMemRange f (K := K)).toRingHom).comp τ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hr : (C r : MvPolynomial σ K) = algebraMap K _ r := rfl
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hr,
        AlgHom.commutes]
      simp [MvPolynomial.algebraMap_eq, aevalEqGtMapAevalEq, aevalEqGtMemRange]
    · intro s
      by_cases h : s ∈ Set.range f
      · obtain ⟨v, rfl⟩ := h
        simp [aevalEq_eq, aevalEqGtMapAevalEq]
      · simp [aevalEq_eq_algebraMap_mvPolynomial f h, aevalEqGtMapAevalEq, hτ s h, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun key Q

def mapMapRingHomAevalEq : MvPolynomial φ (Polynomial (MvPolynomial σ K)) →+* MvPolynomial φ (Polynomial (MvPolynomial φ (FractionRingMvPolynomialDiv f K))) :=
  MvPolynomial.map (Polynomial.mapRingHom (aevalEqGtMemRange f (K := K)).toRingHom)

private theorem mapRingHom_eq_mapRingHom_mul {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : Polynomial B) :
    ∃ d ∈ D.map (Polynomial.C : A →+* Polynomial A), ∃ a,
      Polynomial.mapRingHom g a = Polynomial.mapRingHom g d * b := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial n c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨Polynomial.C d, ⟨d, hd, rfl⟩, Polynomial.monomial n a, ?_⟩
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.map_C, ha,
      Polynomial.C_mul_monomial]

private theorem eq_mul2 {ι A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : MvPolynomial ι B) :
    ∃ d ∈ D.map (C : A →+* MvPolynomial ι A), ∃ a, MvPolynomial.map g a = MvPolynomial.map g d * b := by
  induction b using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial u c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨C d, ⟨d, hd, rfl⟩, monomial u a, ?_⟩
    simp only [MvPolynomial.map_monomial, MvPolynomial.map_C, ha, C_mul_monomial]

private theorem eq_mul3 {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (G : Set A) {y : B}
    (hy : y ∈ Ideal.span (g '' G)) : ∃ d ∈ D, ∃ x ∈ Ideal.span G, g x = g d * y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨1, D.one_mem, x, Ideal.subset_span hx, by simp⟩
  | zero => exact ⟨1, D.one_mem, 0, Ideal.zero_mem _, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨d₁, hd₁, x₁, hx₁, e₁⟩ := h₁
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, d₂ * x₁ + d₁ * x₂,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx₁) (Ideal.mul_mem_left _ _ hx₂), ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | smul c y _ hy' =>
    obtain ⟨d₁, hd₁, x₁, e₁⟩ := h c
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := hy'
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, x₁ * x₂, Ideal.mul_mem_left _ _ hx₂, ?_⟩
    simp only [map_mul, e₁, e₂, smul_eq_mul]
    ring

private abbrev nonZeroDivisorsMvPolynomialDiv (f : φ ↪ σ) (K : Type) [Field K] : Submonoid (MvPolynomial σ K) :=
  (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)).map (rename Subtype.val)

private theorem aevalEq_eq_toRingHom_eq (y : MvPolynomial φ (FractionRingMvPolynomialDiv f K)) :
    ∃ d ∈ nonZeroDivisorsMvPolynomialDiv f K, ∃ x, (aevalEqGtMemRange f (K := K)).toRingHom x = (aevalEqGtMemRange f (K := K)).toRingHom d * y := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction y using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (R := MvPolynomial {s : σ // s ∉ Set.range f} K)
      (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)) a
    refine ⟨rename Subtype.val (d : MvPolynomial {s : σ // s ∉ Set.range f} K), ⟨d, d.2, rfl⟩,
      rename Subtype.val n, ?_⟩
    rw [aevalEq_rename_eq_algebraMap, aevalEq_rename_eq_algebraMap, ← e, map_mul, mul_comm]
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | mul_X p v hp =>
    obtain ⟨d, hd, a, ha⟩ := hp
    exact ⟨d, hd, a * X (f v), by rw [map_mul, ha, aevalEq_eq, mul_assoc]⟩

theorem leadingCoeff_ne_zero_and (G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))))
    (p : Polynomial (MvPolynomial φ (FractionRingMvPolynomialDiv f K))) (hp : p.Monic)
    (hmem : (C p : MvPolynomial φ (Polynomial (MvPolynomial φ (FractionRingMvPolynomialDiv f K)))) ∈ Ideal.span (mapMapRingHomAevalEq f '' G)) :
    ∃ M : Polynomial (MvPolynomial σ K), M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      (C M : MvPolynomial φ (Polynomial (MvPolynomial σ K))) ∈ Ideal.span G := by
  obtain ⟨d, hd, x, hx, e⟩ := eq_mul3 (mapMapRingHomAevalEq f) _
    (eq_mul2 _ _ (mapRingHom_eq_mapRingHom_mul _ _ (aevalEq_eq_toRingHom_eq f))) G hmem
  obtain ⟨d₁, ⟨d₀, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ := hd
  set t := aevalEqGtMemRange f (K := K) (rename Subtype.val q)
  have hlift : ∀ M : Polynomial (MvPolynomial σ K),
      mapMapRingHomAevalEq f (C M) = C (M.map (aevalEqGtMemRange f (K := K)).toRingHom) := by
    intro M
    simp [mapMapRingHomAevalEq]
  have hd : mapMapRingHomAevalEq f (C (Polynomial.C (rename Subtype.val q))) = C (Polynomial.C t) := by
    rw [hlift, Polynomial.map_C]
    rfl
  rw [hd, ← map_mul] at e
  set M := x.coeff 0
  have h6 : x = C M := by
    apply MvPolynomial.map_injective (Polynomial.mapRingHom (aevalEqGtMemRange f (K := K)).toRingHom)
      (Polynomial.map_injective _ (injective_aevalEq_eq f))
    change mapMapRingHomAevalEq f x = mapMapRingHomAevalEq f (C M)
    rw [hlift, e]
    congr 1
    have h0 := congrArg (fun y => y.coeff 0) e
    simp only [mapMapRingHomAevalEq, MvPolynomial.coeff_map] at h0
    simp at h0
    exact h0.symm
  have h8 : M.map (aevalEqGtMemRange f (K := K)).toRingHom = Polynomial.C t * p := by
    have := e
    rw [h6, hlift] at this
    exact C_injective _ _ this
  have hlc : M.leadingCoeff = rename Subtype.val q := by
    apply injective_aevalEq_eq f
    have h1 := Polynomial.leadingCoeff_map_of_injective (injective_aevalEq_eq f (K := K)) M
    rw [h8, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hp.leadingCoeff, mul_one] at h1
    exact h1.symm
  refine ⟨M, ?_, ?_, h6 ▸ hx⟩
  · rw [hlc]
    exact fun h0 => nonZeroDivisors.ne_zero hq
      (rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm))
  · rw [hlc, supported_eq_range_rename]
    exact (AlgHom.mem_range _).mpr ⟨q, rfl⟩

end Arithmetic2.AuxPoly
