import Arithmetic.ExplicitBounds.NSEq.FalseDefImpField

section

noncomputable section
namespace ExplicitBounds2.NSEq
open NumberField IsDedekindDomain

section NSFieldNumber
variable {K : Type} [Field K] [NumberField K]

private theorem subLog_mul_eq_subLog (v : heightOneSpectrumSectionVariable K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    subLogValuation v (y * z) = subLogValuation v y + subLogValuation v z := by
  unfold subLogValuation
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

private theorem subLog_pow_eq_mul (v : heightOneSpectrumSectionVariable K) (y : K) (m : ℤ) : subLogValuation v (y ^ m) = m *
    subLogValuation v y := by
  unfold subLogValuation
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem subLog_inv_eq_sub (v : heightOneSpectrumSectionVariable K) (y : K) : subLogValuation v y⁻¹ = -subLogValuation v y :=
    by
  simpa using subLog_pow_eq_mul v y (-1)

private theorem valuation_lt_one_iff_zero_lt_subLog (v : heightOneSpectrumSectionVariable K) {y : K} (hy : y ≠ 0) :
    v.valuation K y < 1 ↔ 0 < subLogValuation v y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (v.valuation K)).2 hy)
  unfold subLogValuation
  conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

private theorem eq_absNorm_asIdeal_pow (P : heightOneSpectrumSectionVariable K) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk P y = (Ideal.absNorm P.asIdeal : ℝ) ^ (-subLogValuation P y) := by
  have h0 := (Valuation.ne_zero_iff (P.valuation K)).2 hy
  have hu : WithZero.unzero h0 = Multiplicative.ofAdd (WithZero.log (P.valuation K y)) :=
    WithZero.coe_inj.1 (by rw [WithZero.coe_unzero]; exact (WithZero.exp_log h0).symm)
  have hl : WithZero.log (P.valuation K y) = -subLogValuation P y := by
    unfold subLogValuation
    ring
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0,
    hu, toAdd_ofAdd, hl]
  push_cast
  rfl

private theorem posLog_inv_eq_max (P : heightOneSpectrumSectionVariable K) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk P x⁻¹) =
      max (subLogValuation P x : ℝ) 0 * Real.log (Ideal.absNorm P.asIdeal) := by
  have hN : (1 : ℝ) < Ideal.absNorm P.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm P
  rw [eq_absNorm_asIdeal_pow P (inv_ne_zero hx), subLog_inv_eq_sub, neg_neg, Real.posLog_apply,
    Real.log_zpow, max_mul_of_nonneg _ _ (Real.log_nonneg hN.le), zero_mul, max_comm]

private theorem zero_lt_subLog (v : heightOneSpectrumSectionVariable K) {q : ℕ} (hq : q ≠ 0)
    (h : (q : 𝓞 K) ∈ v.asIdeal) : 0 < subLogValuation v (q : K) := by
  have h1 : v.valuation K (algebraMap (𝓞 K) K (q : 𝓞 K)) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) v _).2 h
  rw [map_natCast] at h1
  exact (valuation_lt_one_iff_zero_lt_subLog v (Nat.cast_ne_zero.2 hq)).1 h1

end NSFieldNumber

private theorem subLog_eq_mul_subLog {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (P : heightOneSpectrumSectionVariable F) (w : heightOneSpectrumSectionVariable L) (ι : F →+* L)
    (hS : ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (ι y) < 1) :
    ∃ e : ℤ, 0 < e ∧ ∀ y : F, y ≠ 0 → subLogValuation w (ι y) = e * subLogValuation P y := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F P
  have h8 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h9 : subLogValuation P π = 1 := by
    unfold subLogValuation
    rw [hπ, WithZero.log_exp]
    norm_num
  have hpos : ∀ u : F, u ≠ 0 → (0 < subLogValuation w (ι u) ↔ 0 < subLogValuation P u) := fun u hu => by
    rw [← valuation_lt_one_iff_zero_lt_subLog w ((map_ne_zero ι).2 hu), ← hS,
      valuation_lt_one_iff_zero_lt_subLog P hu]
  have hunit : ∀ u : F, u ≠ 0 → subLogValuation P u = 0 → subLogValuation w (ι u) = 0 := fun u hu h0 => by
    have h1 := hpos u hu
    have h2 := hpos u⁻¹ (inv_ne_zero hu)
    rw [map_inv₀, subLog_inv_eq_sub, subLog_inv_eq_sub] at h2
    omega
  refine ⟨subLogValuation w (ι π), (hpos π h8).2 (by omega), fun y hy => ?_⟩
  set k := subLogValuation P y
  have h10 : π ^ (-k) ≠ 0 := zpow_ne_zero _ h8
  have h11 : y * π ^ (-k) ≠ 0 := mul_ne_zero hy h10
  have hzw := hunit _ h11 (by rw [subLog_mul_eq_subLog P hy h10, subLog_pow_eq_mul, h9]; ring)
  have hy' : y * π ^ (-k) * π ^ k = y := by
    rw [mul_assoc, ← zpow_add₀ h8, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [← hy']
  rw [map_mul, subLog_mul_eq_subLog w ((map_ne_zero ι).2 h11) ((map_ne_zero ι).2 (zpow_ne_zero _ h8)),
    hzw, map_zpow₀, subLog_pow_eq_mul]
  ring

private theorem prime_and_mem {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {m : ℕ} (hm : m ≠ 0) (hmem : (m : R) ∈ I) : ∃ q : ℕ, q.Prime ∧ (q : R) ∈ I := by
  induction m using Nat.recOnPrimePow with
  | zero => exact absurd rfl hm
  | one => exact absurd ((Ideal.eq_top_iff_one I).2 (by simpa using hmem)) hI.ne_top
  | prime_pow_mul a p n hp _ _ ih =>
    rw [Nat.cast_mul] at hmem
    rcases hI.mem_or_mem hmem with h | h
    · exact ⟨p, hp, hI.mem_of_pow_mem n (by simpa using h)⟩
    · exact ih (by rintro rfl; simp at hm) h

private theorem eq168 {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime]
    {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime) (h : (q : R) ∈ I) (h' : (q' : R) ∈ I) :
    q = q' := by
  by_contra h8
  obtain ⟨u, v, huv⟩ : IsCoprime (q : ℤ) (q' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hq').2 h8)
  apply hI.ne_top
  rw [Ideal.eq_top_iff_one, ← Int.cast_one, ← huv]
  push_cast
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')

section NSEqAbsNorm
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

private theorem add_mul_of_sum_infinitePlace (f : InfinitePlace F → ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * f v = ∑ φ : F →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

omit [IsGalois ℚ L] in
private theorem finrank_mul_filter_algEquiv [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L)
    (τ : L →+* ℂ) (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card ≤ Module.finrank ℚ L := by
  let : Algebra F L := (σ : F →+* L).toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  let : Algebra F ℂ := φ.toAlgebra
  have : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  let E := Finset.univ.filter fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ
  let ι : E → (L →ₐ[F] ℂ) := fun g =>
    { toRingHom := τ.comp (g.1 : L →+* L)
      commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.1 g.2).2 r }
  have hinj : Function.Injective ι := fun g g' h =>
    Subtype.ext (AlgEquiv.ext fun y => τ.injective (DFunLike.congr_fun h y))
  have hle := Fintype.card_le_of_injective ι hinj
  rw [Fintype.card_coe, AlgHom.card F L ℂ] at hle
  rw [← Module.finrank_mul_finrank ℚ F L]
  exact Nat.mul_le_mul_left _ hle

private theorem finrank_mul_filter_algEquiv_eq_gt_comp [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L)
    (τ : L →+* ℂ) (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card = Module.finrank ℚ L := by
  refine le_antisymm (finrank_mul_filter_algEquiv σ τ φ) (not_lt.1 fun hlt => ?_)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    (t := (Finset.univ : Finset (F →+* ℂ)))
    (f := fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L))
    (fun _ _ => Finset.mem_univ _)
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have h2 : ∑ ψ : F →+* ℂ, Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = ψ).card < ∑ x2 : F →+* ℂ, Module.finrank ℚ L :=
    Finset.sum_lt_sum (fun ψ _ => finrank_mul_filter_algEquiv σ τ ψ) ⟨φ, Finset.mem_univ _, hlt⟩
  rw [← Finset.mul_sum, ← hsum, Finset.card_univ, hG, Finset.sum_const, Finset.card_univ,
    Embeddings.card F ℂ, smul_eq_mul] at h2
  exact lt_irrefl _ h2

private theorem add_mul_of_finrank_mul (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (f : (F →+* ℂ) → ℝ) :
    (Module.finrank ℚ F : ℝ) * ∑ g : L ≃ₐ[ℚ] L, f ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) =
      Module.finrank ℚ L * ∑ φ : F →+* ℂ, f φ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ
    (fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L)), Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.1 hg).2], Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc]
  congr 1
  exact_mod_cast finrank_mul_filter_algEquiv_eq_gt_comp σ τ φ

private theorem finrank_mul_sum_algEquiv (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (x : F) :
    (Module.finrank ℚ F : ℝ) * ∑ᶠ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) := by
  have arg18 : ∀ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Real.posLog ‖((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹‖ := fun g => by
    rw [show ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹ = (τ (g (σ x)))⁻¹ by simp,
      norm_inv, Real.posLog_apply, Real.log_inv, max_comm]
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun g _ => arg18 g,
    add_mul_of_finrank_mul σ τ (fun φ => Real.posLog ‖φ x⁻¹‖),
    add_mul_of_sum_infinitePlace (fun v => Real.posLog (v x⁻¹)), IsGalois.card_aut_eq_finrank]
  simp only [InfinitePlace.apply]

end NSEqAbsNorm

section Finite
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

private theorem eq320 {P P' : heightOneSpectrumSectionVariable F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  ext a
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P a,
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P' a]
  exact h _

private theorem prime_and_mem_asIdeal (P : heightOneSpectrumSectionVariable F) :
    ∃ q : ℕ, q.Prime ∧ (q : 𝓞 F) ∈ P.asIdeal :=
  haveI := P.isPrime
  prime_and_mem P.asIdeal
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm P)).ne'
    (Ideal.absNorm_mem P.asIdeal)

open scoped Classical in
private theorem card_algEquiv_mul_posLog (f3 : FieldNumberFieldIsGalois2) (σ : F →ₐ[ℚ] L) (w : heightOneSpectrumSectionVariable L) (q : ℕ)
    (hw : LiesOver2 w q) (P : heightOneSpectrumSectionVariable F) (hq : (q : 𝓞 F) ∈ P.asIdeal) {x : F} (hx : x ≠ 0) :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (FinitePlace.mk P x⁻¹) =
      Module.finrank ℚ F * ∑ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
        ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
        max (divDefValuationLe w q (g (σ x))) 0 * Real.log q := by
  have h8 : (0 : ℝ) < subLogValuation P (q : F) := by
    exact_mod_cast zero_lt_subLog P hw.1.ne_zero hq
  have h6 : ∀ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
      ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
      divDefValuationLe w q (g (σ x)) = (subLogValuation P x : ℝ) / subLogValuation P (q : F) := fun g hg => by
    obtain ⟨e, he, x2⟩ :=
      subLog_eq_mul_subLog P w ((g : L →+* L).comp (σ : F →+* L)) (Finset.mem_filter.1 hg).2
    have h1 : subLogValuation w (g (σ x)) = e * subLogValuation P x := x2 x hx
    have h2 : subLogValuation w (q : L) = e * subLogValuation P (q : F) := by
      simpa using x2 (q : F) (Nat.cast_ne_zero.2 hw.1.ne_zero)
    have h9 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    unfold divDefValuationLe
    rw [h1, h2]
    push_cast
    rw [mul_div_mul_left _ _ h9]
  have h10 := f3 L F σ w q P hw hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h10
  have hm : max ((subLogValuation P x : ℝ) / subLogValuation P (q : F)) 0 * subLogValuation P (q : F) = max
      (subLogValuation P x : ℝ) 0 := by
    rw [max_mul_of_nonneg _ _ h8.le, div_mul_cancel₀ _ h8.ne', zero_mul]
  rw [posLog_inv_eq_max P hx, Finset.sum_congr rfl fun g hg => by rw [h6 g hg],
    Finset.sum_const, nsmul_eq_mul]
  linear_combination (-(max ((subLogValuation P x : ℝ) / subLogValuation P (q : F)) 0)) * h10 -
    ((Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)) * hm

private theorem sum_mem_sum_mem_le_sum_mem {α β γ : Type} [Fintype β]
    (T : Finset α) (S : α → Finset β) (f4 : α → γ) (H : γ → β → ℝ) (Q : Finset γ)
    (hH : ∀ q g, 0 ≤ H q g) (hQ : ∀ v ∈ T, f4 v ∈ Q)
    (hinj : ∀ v₁ ∈ T, ∀ v₂ ∈ T, ∀ g, g ∈ S v₁ → g ∈ S v₂ → f4 v₁ = f4 v₂ → v₁ = v₂) :
    ∑ v ∈ T, ∑ g ∈ S v, H (f4 v) g ≤ ∑ q ∈ Q, ∑ g : β, H q g := by
  classical
  have i1 : Set.InjOn (fun p : (Σ _ : α, β) => (f4 p.1, p.2)) ↑(T.sigma S) := by
    rintro ⟨v₁, g₁⟩ h₁ ⟨v₂, g₂⟩ h₂ h
    obtain ⟨hq, rfl⟩ := Prod.mk.inj h
    have m₁ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₁)
    have m₂ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₂)
    obtain rfl := hinj v₁ m₁.1 v₂ m₂.1 g₁ m₁.2 m₂.2 hq
    rfl
  have hsub : (T.sigma S).image (fun p => (f4 p.1, p.2)) ⊆ Q ×ˢ (Finset.univ : Finset β) := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_product.2 ⟨hQ _ (Finset.mem_sigma.1 hp).1, Finset.mem_univ _⟩
  calc ∑ v ∈ T, ∑ g ∈ S v, H (f4 v) g = ∑ p ∈ T.sigma S, H (f4 p.1) p.2 :=
        (Finset.sum_sigma T S (fun p => H (f4 p.1) p.2)).symm
    _ = ∑ r ∈ (T.sigma S).image (fun p => (f4 p.1, p.2)), H r.1 r.2 :=
        (Finset.sum_image (f := fun r => H r.1 r.2) i1).symm
    _ ≤ ∑ r ∈ Q ×ˢ (Finset.univ : Finset β), H r.1 r.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hH r.1 r.2
    _ = ∑ q ∈ Q, ∑ g : β, H q g := Finset.sum_product _ _ _

omit [IsGalois ℚ L] in
private theorem support_primes_eq_gt_sum_algEquiv_max (σ : F →ₐ[ℚ] L) (w : Nat.Primes → heightOneSpectrumSectionVariable L)
    (hw : ∀ q : Nat.Primes, LiesOver2 (w q) q) {x : F} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => ∑ᶠ g : L ≃ₐ[ℚ] L,
      max (divDefValuationLe (w q) q (g (σ x))) 0 * Real.log q).Finite := by
  have h8 : Function.Injective fun q : Nat.Primes => FinitePlace.mk (w q) := by
    intro q₁ q₂ h
    have h' : w q₁ = w q₂ := by
      simpa only [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h
    have : (w q₁).asIdeal.IsPrime := (w q₁).isPrime
    have h2 : ((q₂ : ℕ) : 𝓞 L) ∈ (w q₁).asIdeal := h' ▸ (hw q₂).2
    exact Subtype.ext (eq168 (w q₁).asIdeal q₁.prop q₂.prop (hw q₁).2 h2)
  have hgx : ∀ g : L ≃ₐ[ℚ] L, g (σ x) ≠ 0 := fun g => by simpa using hx
  refine (Set.finite_iUnion fun g => Set.Finite.preimage h8.injOn
    (FinitePlace.hasFiniteMulSupport (hgx g))).subset fun q hq => ?_
  rw [Function.mem_support, finsum_eq_sum_of_fintype] at hq
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  refine Set.mem_iUnion.2 ⟨g, ?_⟩
  change FinitePlace.mk (w q) (g (σ x)) ≠ 1
  have h6 : 0 < divDefValuationLe (w q) q (g (σ x)) := by
    by_contra hle
    exact hg (by rw [max_eq_right (not_lt.1 hle), zero_mul])
  have h9 : (0 : ℝ) < subLogValuation (w q) ((q : ℕ) : L) := by
    exact_mod_cast zero_lt_subLog (w q) q.prop.ne_zero (hw q).2
  have hk : (0 : ℝ) < subLogValuation (w q) (g (σ x)) := by
    unfold divDefValuationLe at h6
    exact (div_pos_iff_of_pos_right h9).1 h6
  have hN : (1 : ℝ) < Ideal.absNorm (w q).asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (w q)
  rw [eq_absNorm_asIdeal_pow _ (hgx g)]
  intro h1
  have h2 := congrArg Real.log h1
  rw [Real.log_zpow, Real.log_one] at h2
  push_cast at h2
  nlinarith [Real.log_pos hN]

private theorem card_algEquiv_mul_sum (f3 : FieldNumberFieldIsGalois2) (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → heightOneSpectrumSectionVariable L) (hw : ∀ q : Nat.Primes, LiesOver2 (w q) q) {x : F} (hx : x ≠ 0)
        :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) ≤
      Module.finrank ℚ F * ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L,
        max (divDefValuationLe (w q) q (g (σ x))) 0 * Real.log q := by
  classical
  have hTfin : (Function.mulSupport fun v : FinitePlace F => v x⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)
  have x2 : ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) =
      ∑ v ∈ hTfin.toFinset, Real.posLog (v x⁻¹) := by
    refine finsum_eq_sum_of_support_subset _ fun v fn94 => ?_
    rw [Set.Finite.coe_toFinset]
    intro h1
    exact fn94 (by beta_reduce at h1 ⊢; rw [h1, Real.posLog_one])
  generalize hTfin.toFinset = T at x2
  have hex : ∀ v : FinitePlace F,
      ∃ q : Nat.Primes, ((q : ℕ) : 𝓞 F) ∈ (FinitePlace.maximalIdeal v).asIdeal :=
    fun v => (prime_and_mem_asIdeal _).elim fun q h => ⟨⟨q, h.1⟩, h.2⟩
  choose x3 hqm using hex
  set c : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => max (divDefValuationLe (w q) q (g (σ x))) 0 * Real.log q
    with hc
  have c0 : ∀ q g, 0 ≤ c q g := fun q g =>
    mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg _)
  have hA : ∀ v : FinitePlace F, ∃ A : Finset (L ≃ₐ[ℚ] L), (∀ g ∈ A, ∀ y : F,
      (FinitePlace.maximalIdeal v).valuation F y < 1 ↔ (w (x3 v)).valuation L (g (σ y)) < 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (v x⁻¹) =
        Module.finrank ℚ F * ∑ g ∈ A, c (x3 v) g := fun v => by
    have h := card_algEquiv_mul_posLog f3 σ (w (x3 v)) (x3 v) (hw (x3 v))
      (FinitePlace.maximalIdeal v) (hqm v) hx
    rw [FinitePlace.mk_maximalIdeal] at h
    exact ⟨_, fun g hg => (Finset.mem_filter.1 hg).2, h⟩
  choose A hA₁ hA₂ using hA
  have x4 := support_primes_eq_gt_sum_algEquiv_max σ w hw hx
  rw [x2, Finset.mul_sum, Finset.sum_congr rfl fun v _ => hA₂ v, ← Finset.mul_sum,
    finsum_eq_sum_of_support_subset _ (s := x4.toFinset ∪ T.image x3)
      fun q hq => Finset.mem_coe.2 (Finset.mem_union_left _ (x4.mem_toFinset.2 hq))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun q _ => finsum_eq_sum_of_fintype (c q)]
  refine sum_mem_sum_mem_le_sum_mem T A x3 c _ c0
    (fun v fn94 => Finset.mem_union_right _ (Finset.mem_image_of_mem _ fn94)) ?_
  intro v₁ _ v₂ _ g hg₁ hg₂ hq
  have h2 := hA₁ v₂ g hg₂
  rw [← hq] at h2
  have hP : FinitePlace.maximalIdeal v₁ = FinitePlace.maximalIdeal v₂ :=
    eq320 fun y => (hA₁ v₁ g hg₁ y).trans (h2 y).symm
  rw [← FinitePlace.mk_maximalIdeal v₁, hP, FinitePlace.mk_maximalIdeal]

end Finite

theorem impField3 : ImpFieldNumberFieldIsGaloisField := by
  intro f3 L F _ _ _ _ _ σ w τ x hw hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have hfin := card_algEquiv_mul_sum f3 σ w hw hx
  have hinf := finrank_mul_sum_algEquiv σ τ x
  unfold AbcStatement2.ht sumPrimesSum
  beta_reduce
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq, div_le_div_iff₀ hd hn]
  nlinarith [hfin, hinf]

end ExplicitBounds2.NSEq
