import Arithmetic.AuxPoly.MemSupportWeight

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma eq_add15 {c d : Polynomial (MvPolynomial σ K)} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma memCoeff_add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : MemCoeffSupport w u F y) (hF' : MemCoeffSupport w u F' y) : MemCoeffSupport w u (F + F') y := by
  classical
  intro β i m hm
  have h10 : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [h10] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma memCoeff_sub {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : MemCoeffSupport w u F y) : MemCoeffSupport w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma memCoeff_monomial {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    MemCoeffSupport w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def ExistsMemSupport (w : σ → ℕ) (u a : φ → ℕ) (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ MemCoeffSupport w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma existsMem_zero2 : ExistsMemSupport w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma ExistsMemSupport.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : ExistsMemSupport w u a G y F) (hF' : ExistsMemSupport w u a G y F') : ExistsMemSupport w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, h6, h8⟩ := hF
  obtain ⟨R', hR', h10, x2⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, memCoeff_add h8 x2⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem h6 h10

private lemma ExistsMemSupport.sub6 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : ExistsMemSupport w u a G y F) : ExistsMemSupport w u a G y (-F) := by
  obtain ⟨R, hR, h6, h8⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, memCoeff_sub h8⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem h6

private lemma ExistsMemSupport.existsMem6 {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : ExistsMemSupport w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) : ExistsMemSupport w u a G y F := by
  obtain ⟨R, hR, h6, h8⟩ := hF'
  refine ⟨R, hR, ?_, h8⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h h6

private lemma existsMem_sum_mem {ι : Type} (s : Finset ι) (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, ExistsMemSupport w u a G y (F i)) : ExistsMemSupport w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => ExistsMemSupport.add) existsMem_zero2 hF

private lemma existsMem_monomial {g : ℕ} (hG : ZeroLtAnd u a g G) (h9 : ∀ v, MemCoeffSupport w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) → ExistsMemSupport w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c h10 hc
  by_cases h11 : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, memCoeff_monomial hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact h11
  push Not at h11
  obtain ⟨v, fn94⟩ := h11
  obtain ⟨hav, x2⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) := (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr fn94)).symm
  have h14 : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : ExistsMemSupport w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine existsMem_sum_mem _ _ fun γ hγ => ?_
    have h15 := x2 γ hγ
    have h16 : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at h15
      exact lt_irrefl _ h15
    have h17 : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, h16]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← h10, map_add, h14]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := eq_add15 hm
    have h₁ := hc j m₁ hm₁
    have h₂ := h9 v γ k m₂ (h17 ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.sub6.existsMem6 ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem fintypeField3 : FintypeFieldImp := by
  intro σ φ K _ _ w u a g y G F hG h9 hF
  classical
  rw [as_sum F]
  exact existsMem_sum_mem _ _ fun β _ => existsMem_monomial hG h9 _ β _ rfl fun i m hm => hF β i m hm

end Arithmetic2.AuxPoly
