import Arithmetic.AuxPoly.MemSupportWeight

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly

section Sec29

variable {φ B : Type} [CommRing B] (u : φ → ℕ)

private def MemSubMonomial (P : MvPolynomial φ B) (t : φ →₀ ℕ) : Prop :=
  ∀ γ ∈ (P - monomial t 1).support, weight u γ < weight u t

private lemma weight_lt_add {P Q : MvPolynomial φ B} {m n : ℕ}
    (hP : ∀ γ ∈ P.support, weight u γ ≤ m) (hQ : ∀ γ ∈ Q.support, weight u γ < n) :
    ∀ γ ∈ (P * Q).support, weight u γ < m + n := by
  classical
  intro γ hγ
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hγ)
  rw [map_add]
  exact Nat.add_lt_add_of_le_of_lt (hP x hx) (hQ y hy)

private lemma weight_le_weight5 {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : MemSubMonomial u P t) :
    ∀ γ ∈ P.support, weight u γ ≤ weight u t := by
  classical
  intro γ hγ
  have hγ' : γ ∈ (monomial t (1 : B) + (P - monomial t 1)).support := by simpa using hγ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ') with h1 | h1
  · rw [Finset.mem_singleton.mp (support_monomial_subset h1)]
  · exact (h γ h1).le

private lemma memSub_monomial_one (t : φ →₀ ℕ) : MemSubMonomial u (monomial t (1 : B)) t := by
  intro γ hγ
  simp at hγ

private lemma memSub_mul_add {P Q : MvPolynomial φ B} {t s : φ →₀ ℕ} (hP : MemSubMonomial u P t) (hQ : MemSubMonomial u Q s) :
    MemSubMonomial u (P * Q) (t + s) := by
  classical
  have hm : monomial (t + s) (1 : B) = monomial t 1 * monomial s 1 := by rw [monomial_mul_monomial, one_mul]
  have e : P * Q - monomial (t + s) 1 = monomial t 1 * (Q - monomial s 1) + Q * (P - monomial t 1) := by
    rw [hm]; ring
  intro γ hγ
  rw [e] at hγ
  rw [map_add]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
  · exact weight_lt_add u
      (fun δ hδ => by rw [Finset.mem_singleton.mp (support_monomial_subset hδ)]) hQ γ h
  · rw [add_comm]
    exact weight_lt_add u (weight_le_weight5 u hQ) hP γ h

private lemma memSub_pow_smul {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : MemSubMonomial u P t) (k : ℕ) :
    MemSubMonomial u (P ^ k) (k • t) := by
  induction k with
  | zero => intro γ hγ; simp at hγ
  | succ k ih => rw [pow_succ, succ_nsmul]; exact memSub_mul_add u ih h

private lemma memSub_prod_mem_pow (G : φ → MvPolynomial φ B) (t : φ → φ →₀ ℕ) (e : φ → ℕ) (s : Finset φ)
    (h : ∀ v, MemSubMonomial u (G v) (t v)) : MemSubMonomial u (∏ v ∈ s, G v ^ e v) (∑ v ∈ s, e v • t v) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro γ hγ; simp at hγ
  | insert v s fn94 ih =>
    rw [Finset.prod_insert fn94, Finset.sum_insert fn94]
    exact memSub_mul_add u (memSub_pow_smul u (h v) (e v)) ih

private lemma mem64 {S : Submodule B (MvPolynomial φ B)} {F : MvPolynomial φ B}
    (h : ∀ γ ∈ F.support, monomial γ (1 : B) ∈ S) : F ∈ S := by
  rw [F.as_sum]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have hγ' : monomial γ (F.coeff γ) = F.coeff γ • monomial γ (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hγ']
  exact Submodule.smul_mem _ _ (h γ hγ)

end Sec29

section Box

variable {φ B : Type} [Fintype φ] [CommRing B]

private def prodPowMul (G : φ → MvPolynomial φ B) (e β : φ →₀ ℕ) : MvPolynomial φ B :=
  (∏ v, G v ^ e v) * monomial β 1

private def sumSmulSingle (a : φ → ℕ) (e β : φ →₀ ℕ) : φ →₀ ℕ :=
  ∑ v, e v • Finsupp.single v (a v) + β

private abbrev impDivLt (a : φ → ℕ) := {p : (φ →₀ ℕ) × (φ →₀ ℕ) // ∀ v, p.2 v < a v}

private lemma sumSmul_eq_mul_add (a : φ → ℕ) (e β : φ →₀ ℕ) (w : φ) :
    sumSmulSingle a e β w = e w * a w + β w := by
  classical
  simp [sumSmulSingle, Finsupp.single_apply]

private lemma eq_and_eq15 {a : φ → ℕ} {e β e' β' : φ →₀ ℕ} (hβ : ∀ v, β v < a v)
    (hβ' : ∀ v, β' v < a v) (h : sumSmulSingle a e β = sumSmulSingle a e' β') : e = e' ∧ β = β' := by
  have key : ∀ w, e w = e' w ∧ β w = β' w := by
    intro w
    have hw := DFunLike.congr_fun h w
    simp only [sumSmul_eq_mul_add] at hw
    have h1 := hβ w
    have h2 := hβ' w
    have h8 : e w = e' w := by
      rcases lt_trichotomy (e w) (e' w) with hl | hl | hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
      · exact hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
    refine ⟨h8, ?_⟩
    rw [h8] at hw
    omega
  exact ⟨Finsupp.ext fun w => (key w).1, Finsupp.ext fun w => (key w).2⟩

variable (u : φ → ℕ) {a : φ → ℕ} {g : ℕ} {G : φ → MvPolynomial φ B}

private lemma memSub_prodPow_sumSmul (hG : ZeroLtAnd u a g G) (e β : φ →₀ ℕ) :
    MemSubMonomial u (prodPowMul G e β) (sumSmulSingle a e β) := by
  refine memSub_mul_add u (memSub_prod_mem_pow u G (fun v => Finsupp.single v (a v)) e Finset.univ fun v => ?_)
    (memSub_monomial_one u β)
  intro γ hγ
  rw [← X_pow_eq_monomial] at hγ
  rw [weight_single, smul_eq_mul, (hG.2 v).1]
  exact (hG.2 v).2 γ hγ

private lemma prodPow_add_single_one (e β : φ →₀ ℕ) (v : φ) :
    prodPowMul G (e + Finsupp.single v 1) β = prodPowMul G e β * G v := by
  classical
  have fn94 : ∏ w, G w ^ (Finsupp.single v 1 : φ →₀ ℕ) w = G v := by
    rw [Finset.prod_eq_single v (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  simp only [prodPowMul, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, fn94]
  ring

private lemma prodPow_mem_span_range {e : φ →₀ ℕ} (he : e ≠ 0) (β : φ →₀ ℕ) :
    prodPowMul G e β ∈ Ideal.span (Set.range G) := by
  obtain ⟨v, fn94⟩ := DFunLike.ne_iff.mp he
  obtain ⟨c, hc⟩ : G v ∣ ∏ w, G w ^ e w :=
    (dvd_pow_self (G v) fn94).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  rw [prodPowMul, hc, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, rfl⟩)

private lemma mem_span_range_impDiv (hG : ZeroLtAnd u a g G) (F : MvPolynomial φ B) :
    F ∈ Submodule.span B (Set.range fun p : impDivLt a => prodPowMul G p.1.1 p.1.2) := by
  suffices hm : ∀ n, ∀ γ : φ →₀ ℕ, weight u γ = n →
      monomial γ (1 : B) ∈ Submodule.span B (Set.range fun p : impDivLt a => prodPowMul G p.1.1 p.1.2) from
    mem64 fun γ _ => hm _ γ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro γ h8
  have ha : ∀ v, 0 < a v := fun v => Nat.pos_of_ne_zero fun h0 => by
    have := (hG.2 v).1
    rw [h0, zero_mul] at this
    exact hG.1.ne this
  let e : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v / a v
  let β : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v % a v
  have hβ : ∀ v, β v < a v := fun v => by simpa [β] using Nat.mod_lt (γ v) (ha v)
  have htop : sumSmulSingle a e β = γ :=
    Finsupp.ext fun v => by simp [sumSmul_eq_mul_add, e, β, Nat.div_add_mod']
  have hmem : prodPowMul G e β ∈ Submodule.span B (Set.range fun p : impDivLt a => prodPowMul G p.1.1 p.1.2) :=
    Submodule.subset_span ⟨⟨(e, β), hβ⟩, rfl⟩
  have h6 : prodPowMul G e β - monomial γ 1 ∈
      Submodule.span B (Set.range fun p : impDivLt a => prodPowMul G p.1.1 p.1.2) := by
    refine mem64 fun δ hδ => ?_
    have h9 := memSub_prodPow_sumSmul u hG e β δ (by rwa [htop])
    rw [htop, h8] at h9
    exact ih _ h9 δ rfl
  simpa using Submodule.sub_mem _ hmem h6

private lemma linearIndependent_impDiv_eq_gt (hG : ZeroLtAnd u a g G) :
    LinearIndependent B fun p : impDivLt a => prodPowMul G p.1.1 p.1.2 := by
  classical
  rw [linearIndependent_iff']
  intro s c hs
  by_contra h8
  push Not at h8
  obtain ⟨i, his, hci⟩ := h8
  obtain ⟨j, hj, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image
    (fun i : impDivLt a => weight u (sumSmulSingle a i.1.1 i.1.2)) ⟨i, Finset.mem_filter.mpr ⟨his, hci⟩⟩
  obtain ⟨hjs, hcj⟩ := Finset.mem_filter.mp hj
  have hcoeff : ∀ i : impDivLt a,
      weight u (sumSmulSingle a i.1.1 i.1.2) ≤ weight u (sumSmulSingle a j.1.1 j.1.2) →
      (prodPowMul G i.1.1 i.1.2).coeff (sumSmulSingle a j.1.1 j.1.2) = if i = j then 1 else 0 := by
    intro i hi
    have h6 : (prodPowMul G i.1.1 i.1.2 - monomial (sumSmulSingle a i.1.1 i.1.2) 1).coeff
        (sumSmulSingle a j.1.1 j.1.2) = 0 := by
      by_contra h0
      exact absurd hi (not_le.mpr (memSub_prodPow_sumSmul u hG _ _ _ (MvPolynomial.mem_support_iff.mpr h0)))
    rw [MvPolynomial.coeff_sub, sub_eq_zero, MvPolynomial.coeff_monomial] at h6
    rw [h6]
    by_cases hij : i = j
    · subst hij
      simp
    · have h8 : sumSmulSingle a i.1.1 i.1.2 ≠ sumSmulSingle a j.1.1 j.1.2 := fun heq => by
        have := eq_and_eq15 i.2 j.2 heq
        exact hij (Subtype.ext (Prod.ext this.1 this.2))
      simp [hij, h8]
  have hc : (∑ i ∈ s, c i • prodPowMul G i.1.1 i.1.2).coeff (sumSmulSingle a j.1.1 j.1.2) =
      (0 : MvPolynomial φ B).coeff (sumSmulSingle a j.1.1 j.1.2) := by rw [hs]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j] at hc
  · rw [MvPolynomial.coeff_smul, hcoeff j le_rfl] at hc
    simp at hc
    exact hcj hc
  · intro i hi hij
    by_cases hci : c i = 0
    · simp [hci]
    · rw [MvPolynomial.coeff_smul, hcoeff i (hmax i (Finset.mem_filter.mpr ⟨hi, hci⟩))]
      simp [hij]
  · intro h
    exact absurd hjs h

end Box

theorem fintypeComm3 : FintypeCommRingImp := by
  intro φ B _ _ u a g G hG F
  classical
  let b : impDivLt a → MvPolynomial φ B := fun p => prodPowMul G p.1.1 p.1.2
  let s₀ : Set (impDivLt a) := {p | p.1.1 ≠ 0}
  let I : Ideal (MvPolynomial φ B) := Ideal.span (Set.range G)
  have hdis : Disjoint (Submodule.span B (b '' s₀)) (Submodule.span B (b '' s₀ᶜ)) :=
    (linearIndependent_impDiv_eq_gt u hG).disjoint_span_image disjoint_compl_right
  have hsup : ∀ F, F ∈ Submodule.span B (b '' s₀) ⊔ Submodule.span B (b '' s₀ᶜ) := by
    intro F
    have := mem_span_range_impDiv u hG F
    rwa [← Set.image_univ, ← Set.union_compl_self s₀, Set.image_union, Submodule.span_union] at this
  have h8 : Submodule.span B (b '' s₀ᶜ) ≤ restrictSupport B {β | ∀ v, β v < a v} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    have h0 : p.1.1 = 0 := not_not.mp hp
    show prodPowMul G p.1.1 p.1.2 ∈ _
    rw [h0]
    simp only [prodPowMul, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
    rw [SetLike.mem_coe, mem_restrictSupport_iff]
    intro x hx
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact p.2
  have h9 : ∀ R : MvPolynomial φ B, (∀ β ∈ R.support, ∀ v, β v < a v) → R ∈ Submodule.span B (b '' s₀ᶜ) :=
    fun R hR => mem64 fun γ hγ =>
      Submodule.subset_span ⟨⟨(0, γ), hR γ hγ⟩, not_not.mpr rfl, by simp [b, prodPowMul]⟩
  have hle : ∀ x ∈ Submodule.span B (b '' s₀), x ∈ I := by
    intro x hx
    refine (Submodule.span_le (p := I.restrictScalars B)).mpr ?_ hx
    rintro _ ⟨p, hp, rfl⟩
    exact prodPow_mem_span_range (G := G) hp p.1.2
  have h10 : ∀ x ∈ I, x ∈ Submodule.span B (b '' s₀) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    refine Submodule.sum_mem _ fun v _ => ?_
    suffices key : ∀ y ∈ Submodule.span B (Set.range b), y * G v ∈ Submodule.span B (b '' s₀) from
      key _ (mem_span_range_impDiv u hG (c v))
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      refine Submodule.subset_span ⟨⟨(p.1.1 + Finsupp.single v 1, p.1.2), p.2⟩, ?_, ?_⟩
      · intro h
        have := DFunLike.congr_fun h v
        simp at this
      · exact prodPow_add_single_one _ _ v
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsup F)
  refine ⟨z, ⟨fun β hβ => h8 hz (Finset.mem_coe.mpr hβ), ?_⟩, ?_⟩
  · rw [← hyz, add_sub_cancel_right]
    exact hle y hy
  · rintro R ⟨hR, x2⟩
    have h11 : F - z ∈ I := by rw [← hyz, add_sub_cancel_right]; exact hle y hy
    have h₀ : R - z ∈ Submodule.span B (b '' s₀) := h10 _ (by
      have := I.sub_mem h11 x2
      rwa [sub_sub_sub_cancel_left] at this)
    have h₁ : R - z ∈ Submodule.span B (b '' s₀ᶜ) := Submodule.sub_mem _ (h9 R hR) hz
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _ h₀ h₁)

end Arithmetic2.AuxPoly
