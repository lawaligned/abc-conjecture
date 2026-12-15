import Arithmetic.AuxPoly.MemSupportWeight

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly

section Box

variable {φ B : Type} [Fintype φ] [CommRing B] (a : φ → ℕ)

private def symmEqGtLemmaImp (i : (v : φ) → Fin (a v)) : φ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (i v : ℕ)

private lemma symmEq_eq (i : (v : φ) → Fin (a v)) (v : φ) : symmEqGtLemmaImp a i v = i v := by
  simp [symmEqGtLemmaImp]

private lemma injective_symmEq : Function.Injective (symmEqGtLemmaImp a) := fun i j h =>
  funext fun v => Fin.ext <| by rw [← symmEq_eq a i v, ← symmEq_eq a j v, h]

private lemma sum_monomial_symmEq_coeff_symmEq_eq [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) (j : (v : φ) → Fin (a v)) :
    (∑ i, monomial (symmEqGtLemmaImp a i) (c i)).coeff (symmEqGtLemmaImp a j) = c j := by
  rw [coeff_sum]
  simp only [coeff_monomial, (injective_symmEq a).eq_iff]
  simp

private lemma sum_monomial_symmEq_coeff [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) {m : φ →₀ ℕ}
    (hm : ¬ ∀ v, m v < a v) : (∑ i, monomial (symmEqGtLemmaImp a i) (c i)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd (fun v => by rw [symmEq_eq]; exact (i v).isLt) hm

private lemma sum_monomial_symmEq_coeff2 [DecidableEq φ] {R : MvPolynomial φ B} (hR : ∀ β ∈ R.support, ∀ v, β v < a v) :
    ∑ i, monomial (symmEqGtLemmaImp a i) (R.coeff (symmEqGtLemmaImp a i)) = R := by
  ext m
  by_cases hm : ∀ v, m v < a v
  · have : m = symmEqGtLemmaImp a fun v => ⟨m v, hm v⟩ := by ext v; rw [symmEq_eq]
    rw [this, sum_monomial_symmEq_coeff_symmEq_eq]
  · rw [sum_monomial_symmEq_coeff a _ hm]
    exact (MvPolynomial.notMem_support_iff.mp fun h => hm (hR m h)).symm

variable (G : φ → MvPolynomial φ B)

private def MvPolynomialExistsMvPolynomial : Prop :=
  ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
    (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

private lemma linearCombination_eq_gt_span [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) :
    Fintype.linearCombination B
        (fun i => Ideal.Quotient.mk (Ideal.span (Set.range G)) (monomial (symmEqGtLemmaImp a i) (1 : B))) c =
      Ideal.Quotient.mk _ (∑ i, monomial (symmEqGtLemmaImp a i) (c i)) := by
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, algebraMap_eq, C_mul_monomial, mul_one]

private def ofBijectiveLinearCombinationEq [DecidableEq φ] (hG : MvPolynomialExistsMvPolynomial a G) :
    (((v : φ) → Fin (a v)) → B) ≃ₗ[B] MvPolynomial φ B ⧸ Ideal.span (Set.range G) :=
  LinearEquiv.ofBijective
    (Fintype.linearCombination B fun i => Ideal.Quotient.mk _ (monomial (symmEqGtLemmaImp a i) (1 : B))) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc => ?_, fun y => ?_⟩
    · rw [linearCombination_eq_gt_span, Ideal.Quotient.eq_zero_iff_mem] at hc
      have h8 : ∀ β ∈ (∑ i, monomial (symmEqGtLemmaImp a i) (c i)).support, ∀ v, β v < a v := fun β hβ => by
        by_contra h
        exact (MvPolynomial.mem_support_iff.mp hβ) (sum_monomial_symmEq_coeff a c h)
      have hP : ∑ i, monomial (symmEqGtLemmaImp a i) (c i) = 0 :=
        (hG _).unique ⟨h8, by rw [sub_self]; exact zero_mem _⟩ ⟨fun β hβ => by simp at hβ, by rwa [sub_zero]⟩
      funext i
      rw [← sum_monomial_symmEq_coeff_symmEq_eq a c i, hP, Pi.zero_apply]
      rfl
    · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨R, ⟨hR, h6⟩, -⟩ := hG F
      exact ⟨fun i => R.coeff (symmEqGtLemmaImp a i), by
        rw [linearCombination_eq_gt_span, sum_monomial_symmEq_coeff2 a hR]; exact (Ideal.Quotient.eq.mpr h6).symm⟩

private lemma ofBijective_eq_sum_monomial [DecidableEq φ] (hG : MvPolynomialExistsMvPolynomial a G) (c : ((v : φ) → Fin (a v)) → B) :
    ofBijectiveLinearCombinationEq a G hG c = Ideal.Quotient.mk _ (∑ i, monomial (symmEqGtLemmaImp a i) (c i)) :=
  linearCombination_eq_gt_span a G c

private def ofEquivFunOfBijectiveSymm [DecidableEq φ] (hG : MvPolynomialExistsMvPolynomial a G) :
    Module.Basis ((v : φ) → Fin (a v)) B (MvPolynomial φ B ⧸ Ideal.span (Set.range G)) :=
  Module.Basis.ofEquivFun (ofBijectiveLinearCombinationEq a G hG).symm

private lemma ofEquiv_eq_monomial_symmEq [DecidableEq φ] (hG : MvPolynomialExistsMvPolynomial a G) (i : (v : φ) → Fin (a v)) :
    ofEquivFunOfBijectiveSymm a G hG i = Ideal.Quotient.mk _ (monomial (symmEqGtLemmaImp a i) (1 : B)) := by
  simp only [ofEquivFunOfBijectiveSymm, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  rw [ofBijective_eq_sum_monomial]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp), Pi.single_eq_same]

private lemma ofEquiv_repr_span_range [DecidableEq φ] (hG : MvPolynomialExistsMvPolynomial a G) {F R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) (h6 : F - R ∈ Ideal.span (Set.range G)) (i : (v : φ) → Fin (a v)) :
    (ofEquivFunOfBijectiveSymm a G hG).repr (Ideal.Quotient.mk (Ideal.span (Set.range G)) F) i = R.coeff (symmEqGtLemmaImp a i) := by
  have : Ideal.Quotient.mk (Ideal.span (Set.range G)) F =
      ofBijectiveLinearCombinationEq a G hG (fun i : (v : φ) → Fin (a v) => R.coeff (symmEqGtLemmaImp a i)) := by
    rw [ofBijective_eq_sum_monomial, sum_monomial_symmEq_coeff2 a hR]
    exact Ideal.Quotient.eq.mpr h6
  rw [ofEquivFunOfBijectiveSymm, Module.Basis.ofEquivFun_repr_apply, this, LinearEquiv.symm_apply_apply]

end Box

section Weight

variable {σ K : Type} [Field K] (w : σ → ℕ)

private def MemCoeffSupportWeightAdd (c y : ℕ) (P : Polynomial (MvPolynomial σ K)) : Prop :=
  ∀ i, ∀ m ∈ (P.coeff i).support, weight w m + c ≤ y

private lemma MemCoeffSupportWeightAdd.trivObj (c y : ℕ) : MemCoeffSupportWeightAdd w c y (0 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  simp at hm

private lemma MemCoeffSupportWeightAdd.one_one : MemCoeffSupportWeightAdd w 0 0 (1 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  rw [Polynomial.coeff_one] at hm
  split_ifs at hm <;> simp_all

variable {w}

private lemma MemCoeffSupportWeightAdd.add {c y : ℕ} {P Q : Polynomial (MvPolynomial σ K)} (hP : MemCoeffSupportWeightAdd w c y P)
    (hQ : MemCoeffSupportWeightAdd w c y Q) : MemCoeffSupportWeightAdd w c y (P + Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_add] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  exacts [hP i m h, hQ i m h]

private lemma MemCoeffSupportWeightAdd.mul {c₁ c₂ y₁ y₂ : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : MemCoeffSupportWeightAdd w c₁ y₁ P) (hQ : MemCoeffSupportWeightAdd w c₂ y₂ Q) : MemCoeffSupportWeightAdd w (c₁ + c₂) (y₁ + y₂) (P * Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  have h₁ := hP x.1 m₁ hm₁
  have h₂ := hQ x.2 m₂ hm₂
  rw [map_add]
  omega

private lemma MemCoeffSupportWeightAdd.smul13 {c y : ℕ} {P : Polynomial (MvPolynomial σ K)} (s : ℤˣ)
    (hP : MemCoeffSupportWeightAdd w c y P) : MemCoeffSupportWeightAdd w c y (s • P) := by
  intro i m hm
  rw [Units.smul_def, Polynomial.coeff_smul] at hm
  exact hP i m (MvPolynomial.support_smul hm)

private lemma MemCoeffSupportWeightAdd.aux16 {ι : Type} (s : Finset ι) {c y : ℕ} {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, MemCoeffSupportWeightAdd w c y (P j)) : MemCoeffSupportWeightAdd w c y (∑ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact MemCoeffSupportWeightAdd.trivObj w c y
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma MemCoeffSupportWeightAdd.aux5 {ι : Type} (s : Finset ι) {c y : ι → ℕ} {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, MemCoeffSupportWeightAdd w (c j) (y j) (P j)) :
    MemCoeffSupportWeightAdd w (∑ j ∈ s, c j) (∑ j ∈ s, y j) (∏ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MemCoeffSupportWeightAdd.one_one w
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Weight

section Shift

variable {σ φ K : Type} [Field K]

private lemma coeff_eq_coeff_mul (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (Q : MvPolynomial σ K)
    (β : φ →₀ ℕ) : (fn128 τ Q).coeff β = Polynomial.C ((τ Q).coeff β) * Polynomial.X := by
  rw [fn128, coeff_C_mul, coeff_map, mul_comm]

private lemma mem_coeff_support {τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)}
    {Q : MvPolynomial σ K} {β : φ →₀ ℕ} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ (((fn128 τ Q).coeff β).coeff i).support) : m ∈ ((τ Q).coeff β).support := by
  rw [coeff_eq_coeff_mul, Polynomial.coeff_C_mul_X] at hm
  split_ifs at hm
  · exact hm
  · simp at hm

end Shift

theorem fintypeComm2 : FintypeCommImpFintypeField := by
  intro hU hW hD hM σ φ K _ _ _ _ w f τ U a γ g δ J hF hδ tendstoAtTop
  classical
  obtain ⟨f₀, hf₀, h, M, hh, hlc, x2, x3⟩ := hM σ φ K w f τ U a γ g hF
  let G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)) := fun v => X v ^ a v + fn128 τ (h v)
  have hwt : ∀ Q ∈ U, ∀ β i, ∀ m ∈ (((fn128 τ Q).coeff β).coeff i).support,
      weight w m + weight (w ∘ f) β ≤ γ :=
    fun Q hQ β i m hm => hF.shift.total Q γ (hF.memMemSupport Q hQ) β m (mem_coeff_support hm)
  have z1 : ZeroLtAnd (w ∘ f) a g G := by
    refine ⟨(Nat.zero_le γ).trans_lt hF.lt, fun v => ⟨hF.box v, fun β hβ => ?_⟩⟩
    have h8 : (fn128 τ (h v)).coeff β ≠ 0 := by
      simpa only [G, add_sub_cancel_left, MvPolynomial.mem_support_iff] using hβ
    obtain ⟨i, hi⟩ : ∃ i, ((fn128 τ (h v)).coeff β).coeff i ≠ 0 := by
      by_contra hc
      exact h8 (Polynomial.ext fun n => by rw [not_exists_not.mp hc n, Polynomial.coeff_zero])
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hi
    have := hwt _ (hh v) β i m (MvPolynomial.mem_support_iff.mpr hm)
    exact (le_add_self.trans this).trans_lt hF.lt
  have h9 : ∀ v, MemCoeffSupport w (w ∘ f) (G v) g := by
    intro v β i m hm
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hX | hX
    · rw [coeff_X_pow] at hX
      split_ifs at hX with hβ
      · subst hβ
        rw [Polynomial.coeff_one] at hX
        split_ifs at hX
        · rw [MvPolynomial.support_one, Finset.mem_singleton] at hX
          rw [hX, map_zero, zero_add, weight_single, smul_eq_mul, Function.comp_apply, hF.box v]
        · simp at hX
      · simp at hX
    · exact (hwt _ (hh v) β i m hX).trans hF.lt.le
  have hG : MvPolynomialExistsMvPolynomial a G := hU φ _ (w ∘ f) a g G z1
  let g₀ := fn128 τ f₀
  have h10 : ∀ i : (v : φ) → Fin (a v), MemCoeffSupport w (w ∘ f) (g₀ * monomial (symmEqGtLemmaImp a i) 1)
      (γ + weight (w ∘ f) (symmEqGtLemmaImp a i)) := by
    intro i β j m hm
    rw [coeff_mul_monomial'] at hm
    split_ifs at hm with hle
    · rw [mul_one] at hm
      have h₁ := hwt f₀ hf₀ _ j m hm
      have h₂ : weight (w ∘ f) β = weight (w ∘ f) (β - symmEqGtLemmaImp a i) + weight (w ∘ f) (symmEqGtLemmaImp a i) := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      omega
    · simp at hm
  choose R x4 x5 x6 using fun i : (v : φ) → Fin (a v) =>
    hW σ φ K w (w ∘ f) a g _ G (g₀ * monomial (symmEqGtLemmaImp a i) 1) z1 h9 (h10 i)
  let N := Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) g₀)
  have hentry : ∀ i' i, Algebra.leftMulMatrix (ofEquivFunOfBijectiveSymm a G hG) (Ideal.Quotient.mk _ g₀) i' i =
      (R i).coeff (symmEqGtLemmaImp a i') := by
    intro i' i
    rw [Algebra.leftMulMatrix_eq_repr_mul, ofEquiv_eq_monomial_symmEq, ← map_mul, ofEquiv_repr_span_range a G hG (x4 i) (x5 i)]
  have h11 : N = ∑ π : Equiv.Perm ((v : φ) → Fin (a v)),
      Equiv.Perm.sign π • ∏ i, (R i).coeff (symmEqGtLemmaImp a (π i)) := by
    simp only [N, Algebra.norm_eq_matrix_det (ofEquivFunOfBijectiveSymm a G hG), Matrix.det_apply, hentry]
  obtain ⟨q, z, hz, x7⟩ := Ideal.mem_span_insert.mp x3
  have h14 : M ^ Fintype.card ((v : φ) → Fin (a v)) =
      Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) q) * N := by
    rw [← Algebra.norm_algebraMap_of_basis (ofEquivFunOfBijectiveSymm a G hG), ← map_mul]
    congr 1
    rw [IsScalarTower.algebraMap_apply _ (MvPolynomial φ (Polynomial (MvPolynomial σ K))) _,
      Ideal.Quotient.algebraMap_eq, MvPolynomial.algebraMap_eq, x7, map_add, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero]
  have h15 : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) =
      (Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) q)).leadingCoeff *
        N.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_pow, h14, Polynomial.leadingCoeff_mul]
  have h8 : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) ≠ 0 := pow_ne_zero _ hlc
  have h16 : N.leadingCoeff ≠ 0 := fun h0 => h8 (by rw [h15, h0, mul_zero])
  have hRS : N.leadingCoeff ∈ supported K (Set.range f)ᶜ :=
    hD σ K _ _ _ h8 (Subalgebra.pow_mem _ x2 _) (Dvd.intro_left _ h15.symm)
  let J' : Ideal (Polynomial (MvPolynomial σ K)) := J.map Polynomial.C
  let I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    { carrier := {F | ∀ β, weight (w ∘ f) β ≤ δ → F.coeff β ∈ J'}
      add_mem' := fun hF hG β hβ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact J'.add_mem (hF β hβ) (hG β hβ)
      zero_mem' := fun β _ => by simp
      smul_mem' := fun c F hF β hβ => by
        rw [smul_eq_mul, coeff_mul]
        refine J'.sum_mem fun x hx => J'.mul_mem_left _ (hF _ ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        calc weight (w ∘ f) x.2 ≤ weight (w ∘ f) x.1 + weight (w ∘ f) x.2 := Nat.le_add_left _ _
          _ = weight (w ∘ f) β := by rw [← map_add, hx]
          _ ≤ δ := hβ }
  have h17 : ∀ Q ∈ U, fn128 τ Q ∈ I := fun Q hQ β hβ => by
    rw [coeff_eq_coeff_mul]
    exact J'.mul_mem_right _ (Ideal.mem_map_of_mem _ (tendstoAtTop Q hQ β hβ))
  have h18 : ∀ v, G v ∈ I := fun v β hβ => by
    have h8 : Finsupp.single v (a v) ≠ β := by
      rintro rfl
      rw [weight_single, smul_eq_mul, Function.comp_apply, hF.box v] at hβ
      omega
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow]
    simp only [h8, ite_false, zero_add]
    exact h17 _ (hh v) β hβ
  have h19 : Ideal.span (Set.range G) ≤ I := Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact h18 v)
  have h20 : ∀ i' i, weight (w ∘ f) (symmEqGtLemmaImp a i') ≤ δ → (R i).coeff (symmEqGtLemmaImp a i') ∈ J' := by
    intro i' i hi'
    have h₁ : g₀ * monomial (symmEqGtLemmaImp a i) 1 ∈ I := I.mul_mem_right _ (h17 f₀ hf₀)
    have h₂ := I.sub_mem h₁ (h19 (x5 i))
    rw [sub_sub_cancel] at h₂
    exact h₂ _ hi'
  let L := Finset.univ.filter fun i : (v : φ) → Fin (a v) => weight (w ∘ f) (symmEqGtLemmaImp a i) ≤ δ
  have h22 : N ∈ J' ^ L.card := by
    rw [h11]
    refine Ideal.sum_mem _ fun π _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i => weight (w ∘ f) (symmEqGtLemmaImp a (π i)) ≤ δ]
    refine Ideal.mul_mem_right _ _ ?_
    have hc : (Finset.univ.filter fun i => weight (w ∘ f) (symmEqGtLemmaImp a (π i)) ≤ δ).card = L.card :=
      Finset.card_bij (fun i _ => π i) (by simp [L]) (fun _ _ _ _ h => π.injective h)
        (fun j hj => ⟨π.symm j, by simpa [L] using hj, by simp⟩)
    rw [← hc, ← Finset.prod_const]
    exact Ideal.prod_mem_prod fun i hi => h20 _ _ (Finset.mem_filter.mp hi).2
  have h24 : N.leadingCoeff ∈ J ^ L.card := by
    have : N ∈ (J ^ L.card).map Polynomial.C := by rw [Ideal.map_pow]; exact h22
    exact Ideal.mem_map_C_iff.mp this _
  have hρ : {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard = L.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (injective_symmEq a)]
    congr 1
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, L]
    constructor
    · intro hβ
      have hlt : ∀ v, β v < a v := fun v => by
        have h₁ : β v * w (f v) ≤ weight (w ∘ f) β := by
          have := Finset.single_le_sum (f := fun v => β v • (w ∘ f) v) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ v)
          simpa [weight_eq_sum] using this
        have h₂ := hF.box v
        by_contra hc
        have := Nat.mul_le_mul_right (w (f v)) (not_lt.mp hc)
        linarith
      refine ⟨fun v => ⟨β v, hlt v⟩, ?_, ?_⟩
      · have : (symmEqGtLemmaImp a fun v => ⟨β v, hlt v⟩) = β := by ext v; rw [symmEq_eq]
        rwa [this]
      · ext v; rw [symmEq_eq]
    · rintro ⟨i, hi, rfl⟩
      exact hi
  have m2 : MemCoeffSupportWeightAdd w (∑ i, weight (w ∘ f) (symmEqGtLemmaImp a i))
      (Fintype.card ((v : φ) → Fin (a v)) * γ + ∑ i, weight (w ∘ f) (symmEqGtLemmaImp a i)) N := by
    rw [h11]
    refine MemCoeffSupportWeightAdd.aux16 _ fun π _ => MemCoeffSupportWeightAdd.smul13 _ ?_
    have := MemCoeffSupportWeightAdd.aux5 Finset.univ (c := fun i => weight (w ∘ f) (symmEqGtLemmaImp a (π i)))
      (y := fun i => γ + weight (w ∘ f) (symmEqGtLemmaImp a i)) fun i _ => fun j m hm => x6 i _ j m hm
    rwa [Equiv.sum_comp π (fun i => weight (w ∘ f) (symmEqGtLemmaImp a i)), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at this
  have hcard : Fintype.card ((v : φ) → Fin (a v)) = ∏ v, a v := by simp [Fintype.card_pi]
  refine ⟨N.leadingCoeff, h16, hRS, by rw [hρ]; exact h24, fun m hm => ?_⟩
  have := Nat.le_of_add_le_add_right (m2 N.natDegree m hm)
  rwa [hcard, mul_comm] at this

end Arithmetic2.AuxPoly
