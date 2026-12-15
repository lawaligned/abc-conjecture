import Arithmetic.ExplicitBounds.NSDominates.OptionFinAbbrevEqOption

noncomputable section

namespace ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize

open MvPolynomial

theorem field_eq_elim {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    field3 c x (X v) = Sum.elim c x v := by
  simp [field3]

private theorem eq238 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : ℤ) :
    field3 c x (C a) = a := by
  simp [field3]

private theorem field_eq_none_mul {γ ι φ : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : MvPolynomial (Option γ ⊕ OptionFinAbbrevEqOption ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : OptionFinAbbrevEqOption ι φ → R) (c : γ → R)
        (t : ι → R), (∀ g, c' (some g) = c' none * c g) →
        (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          field3 c' x Q = (c' none * x (.inl none)) ^ K * field3 c t P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun K _ => ⟨C a * (X (.inl none) * X (.inr (.inl none))) ^ K, ?_⟩⟩
    intro R _ c' x c t _ _
    simp only [map_mul, map_pow, field_eq_elim, eq238, Sum.elim_inl, Sum.elim_inr]
    ring
  | add p q hp hq =>
    obtain ⟨Fpbar, x2⟩ := hp
    obtain ⟨x3, x4⟩ := hq
    refine ⟨max Fpbar x3, fun K hK => ?_⟩
    obtain ⟨x5, hQp⟩ := x2 K ((le_max_left _ _).trans hK)
    obtain ⟨Qq, hQq⟩ := x4 K ((le_max_right _ _).trans hK)
    refine ⟨x5 + Qq, fun R _ c' x c t hc hx => ?_⟩
    rw [map_add, map_add, hQp R c' x c t hc hx, hQq R c' x c t hc hx, mul_add]
  | mul_X p v hp =>
    obtain ⟨K₀, hK₀⟩ := hp
    refine ⟨K₀ + 1, fun K hK => ?_⟩
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨Q, hQ⟩ := hK₀ K' (by omega)
    rcases v with g | l
    · refine ⟨Q * X (.inl (some g)) * X (.inr (.inl none)), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, field_eq_elim, Sum.elim_inl, Sum.elim_inr, hc]
      ring
    · refine ⟨Q * X (.inr (.inl (some l))) * X (.inl none), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, field_eq_elim, Sum.elim_inl, Sum.elim_inr, hx]
      ring

private theorem field_eq_none_mul_of_exists_ge {γ ι φ κ : Type} [Finite κ]
    (P : κ → MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : κ → MvPolynomial (Option γ ⊕ OptionFinAbbrevEqOption ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : OptionFinAbbrevEqOption ι φ → R) (c : γ → R)
        (t : ι → R), (∀ g, c' (some g) = c' none * c g) →
        (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          ∀ k, field3 c' x (Q k) = (c' none * x (.inl none)) ^ K * field3 c t (P
              k) := by
  have := Fintype.ofFinite κ
  choose K₀ hK₀ using fun k => field_eq_none_mul (φ := φ) (P k)
  refine ⟨Finset.univ.sup K₀, fun K hK => ?_⟩
  choose Q hQ using fun k => hK₀ k K ((Finset.le_sup (Finset.mem_univ k)).trans hK)
  exact ⟨Q, fun R _ c' x c t hc hx k => hQ k R c' x c t hc hx⟩

theorem field_eq_field_eval {γ ι ζ φ : Type} (𝒜 : MvPolynomialPolynomialMvPolynomial γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R)
    (h : field8 c t Θ 𝒜.W = 0) (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    field8 c t Θ q = field3 c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = field3 c t (-𝒜.W.coeff 0) := by
    rw [field8, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, field8, Polynomial.eval₂_at_apply]

theorem mul_eq_iff_mul {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d)
    (hu : IsUnit u) (hn : u * n = d * b) : d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem mul_eq_iff_mul_eq_mul_add {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s)) (hn : u * s * n = d * (m * s - u * v)) :
    d * a = n ↔ m * s = u * (v + a * s) := by
  rw [mul_eq_iff_mul hd hus hn]
  constructor <;> intro h <;> linear_combination -h

theorem commRing5 {γ ι ζ φ : Type} [Fintype ζ] [Fintype φ] (𝒜 : MvPolynomialPolynomialMvPolynomial γ ι ζ φ) (A e
    : ℕ)
    (hW : 𝒜.W.natDegree = 1) : ∃ den cof num, CommRingOptionImp 𝒜 A e den cof num := by
  classical
  set θ := -𝒜.W.coeff 0
  obtain ⟨K₁, h₁⟩ := field_eq_none_mul (φ := φ) 𝒜.D
  obtain ⟨K₂, h₂⟩ := field_eq_none_mul (φ := φ) (∏ f, (𝒜.β f).eval θ)
  obtain ⟨K₃, h₃⟩ := field_eq_none_mul_of_exists_ge (φ := φ) fun f => (𝒜.β f).eval θ
  obtain ⟨lePow7, h₄⟩ := field_eq_none_mul_of_exists_ge (φ := φ) fun h6 : φ × ζ =>
    (𝒜.z h6.1 h6.2).eval θ
  obtain ⟨x2, h₅⟩ := field_eq_none_mul_of_exists_ge (φ := φ) fun f =>
    𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval θ
  set K := K₁ + K₂ + K₃ + lePow7 + x2
  obtain ⟨x3, hD⟩ := h₁ K (by omega)
  obtain ⟨x4, hP⟩ := h₂ K (by omega)
  obtain ⟨x5, hB⟩ := h₃ K (by omega)
  obtain ⟨x6, eqGt5⟩ := h₄ K (by omega)
  obtain ⟨x7, hE⟩ := h₅ K (by omega)
  set N : MvPolynomial (Option γ ⊕ OptionFinAbbrevEqOption ι φ) ℤ := X (.inl none) * X (.inr (.inl none))
  set n : MvPolynomial (Option γ ⊕ OptionFinAbbrevEqOption ι φ) ℤ :=
    ∏ f, X (.inr (OptionFinAbbrevEqOption.fn117 f true)) * X (.inr (OptionFinAbbrevEqOption.fn117 f false))
  set S : Fin 4 → Bool → MvPolynomial (Option γ ⊕ OptionFinAbbrevEqOption ι φ) ℤ := fun j s =>
    ∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (OptionFinAbbrevEqOption.fn117 f s)) ^ A * x7 f
  set U : Fin 2 → MvPolynomial (Option γ ⊕ OptionFinAbbrevEqOption ι φ) ℤ := fun j => X (.inr (.inr (.inr j)))
  set y : MvPolynomial (Option γ ⊕ OptionFinAbbrevEqOption ι φ) ℤ := X (.inr (.inl none)) ^ A
  refine ⟨N ^ (K + 1) * (y * x3 * (∏ f, x5 f) * n * U 0 * U 1 * S 2 true),
    N * x4 * x3 * (∏ f, x5 f) * n * U 0 * N ^ K * X (.inr (.inl none)) ^ e,
    fun l => Option.elim l
      (N ^ (K + 1) * (y * x3 * (∏ f, x5 f) * n * U 1) * (U 1 * S 2 true - U 0 * S 3 false))
      fun h8 => N ^ (K + 1) * (y * (∏ f, x5 f) * n * U 0 * U 1 * S 2 true) *
        (X (.inr (OptionFinAbbrevEqOption.fn117 h8.1 h8.2.1)) * x6 (h8.1, h8.2.2)),
    fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩⟩
  · simp only [N, map_mul, map_pow, field_eq_elim, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have h9 := field_eq_field_eval 𝒜 hW c t Θ hΘ
    have hS : ∀ j s, field3 c' x (S j s) = (c' none * x (.inl none)) ^ K *
        sumInrInl A x (field3 c t 𝒜.D)
            (fun f => field3 c t ((𝒜.β f).eval θ)) j s := by
      intro j s
      simp only [S, map_sum, map_mul, map_pow, field_eq_elim, Sum.elim_inr, hE R c' x c t hc hx,
        map_prod, sumInrInl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [h9, N, n, U, y, map_mul, map_pow, map_prod, field_eq_elim, Sum.elim_inl,
      Sum.elim_inr, hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hS]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
        h2.pow A, true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, field_eq_elim, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx, eqGt5 R c' x c t hc hx, hS] at h'
          exact (mul_eq_iff_mul hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, field_eq_elim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hS] at h'
          exact (mul_eq_iff_mul_eq_mul_add hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, field_eq_elim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hS]
          exact (mul_eq_iff_mul_eq_mul_add hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, field_eq_elim, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx, eqGt5 R c' x c t hc hx, hS]
          exact (mul_eq_iff_mul hu hD' (by ring)).mpr (hs f s i)

end ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize
