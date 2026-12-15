import Arithmetic.ExplicitBounds.NSDominates.Lemmas

noncomputable section

namespace ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize

open NumberField Module _root_.AbcStatement2

section Substitution

variable {γ α R : Type} [CommRing R]

private lemma specialize_mvPolynomial_eq (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  simp [specialize]

private lemma specialize_add_eq_specialize (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  simp [specialize]

private lemma specialize_mul_inl_eq (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  simp [specialize]

private lemma specialize_mul_inr_eq (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  simp [specialize]

private lemma mvPolynomial_totalDegree_le_one (l : α) :
    (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans (by simp)

end Substitution

section Sec86

variable {F : Type} [Field F] [NumberField F]

private lemma logMax_le_logPlus_mul (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    Arithmetic2.NSFactPrimeField.logMaxOne (k : 𝓞 F) ≤ (⌈Arithmetic2.logPlus k⌉₊ : ℝ) * L := by
  rw [NSZeroLeOne.logMax_eq_logPlus]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma logMax_add_le_add {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : Arithmetic2.NSFactPrimeField.logMaxOne A ≤ N₁ * L)
    (h₂ : Arithmetic2.NSFactPrimeField.logMaxOne B ≤ N₂ * L) (hL : 1 ≤ L) :
    Arithmetic2.NSFactPrimeField.logMaxOne (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  have h₁' : 0 ≤ (N₁ : ℝ) * L := by positivity
  have h₂' : 0 ≤ (N₂ : ℝ) * L := by positivity
  refine (NSZeroLeOne.logMax_add_le_max_logMax_add_one A B).trans ?_
  push_cast
  linarith [max_le_add_of_nonneg h₁' h₂', max_le_max h₁ h₂]

private lemma logMax_mul_le_add {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : Arithmetic2.NSFactPrimeField.logMaxOne A ≤ N * L)
    (h₂ : Arithmetic2.NSFactPrimeField.logMaxOne B ≤ L) :
    Arithmetic2.NSFactPrimeField.logMaxOne (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (NSZeroLeOne.logMax_mul_le_logMax_add_logMax A B).trans ?_
  push_cast
  linarith

end Sec86

theorem fieldNumber20 : FieldNumberFieldIdeal := by
  intro F _ _ I hI t ht
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have h8 : 1 ≤ d := Nat.one_le_cast.mpr Module.finrank_pos
  have x2 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hN1 : 1 ≤ Ideal.absNorm I :=
    Nat.one_le_iff_ne_zero.mpr fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have h6 : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast hN1
  set D := ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) with hD
  set s := D / d with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hds : d * s = D := by rw [hs]; field_simp
  have h9 : (Ideal.absNorm I : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (t w - s) ^ w.mult := by
    have e : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - s) = Real.log (Ideal.absNorm I) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, x2, hds, hD]
      ring
    simp only [← Real.exp_nat_mul, ← Real.exp_sum, e, Real.exp_log h6, le_refl]
  obtain ⟨u, x3, hu0, x4⟩ := ne_zero_and_infinitePlace2 I hI _ (fun w => Real.exp_pos _) h9
  have h10 : ∀ w : InfinitePlace F, 0 < w (u : F) :=
    fun w => InfinitePlace.pos_iff.mpr (by exact_mod_cast hu0)
  have h11 : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ Arithmetic2.NSFactPrimeField.oneAddLog4 F + (t w - s) :=
      fun w => by
    simpa [Real.log_mul, Real.log_exp] using Real.log_le_log (h10 w) (x4 w)
  have hnorm :
      Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * Real.log (w (u : F)) := by
    rw [← logPlus_norm_eq_sum_infinitePlace_mult_mul u hu0, ← logPlus_eq_log hN1]
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 x3)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hu0)) hdvd
    refine logPlus_le_logPlus2 ?_
    rw [Int.cast_natCast, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hle
  set X : ℕ := ⌈Real.exp s⌉₊ with hX
  have hy1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
  have h14 : Real.exp s ≤ X := Nat.le_ceil _
  have h15 : (0 : ℝ) < X := by linarith
  have h16 : s ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) h14
  have h17 : Real.log X ≤ s + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos s).le
    have := Real.log_le_log h15 (show (X : ℝ) ≤ 2 * Real.exp s by linarith)
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have h18 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := fun w => by
    rw [show (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * u by push_cast; ring, map_mul,
      InfinitePlace.map_natCast, Real.log_mul h15.ne' (h10 w).ne']
  set e : InfinitePlace F → ℝ := fun w => Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w with he
  set A := Arithmetic2.NSFactPrimeField.oneAddLog4 F + Real.log 2
  have hA : A ≤ 2 * Arithmetic2.NSFactPrimeField.oneAddLog4 F := by linarith [Real.log_two_lt_d9, one_le_oneAdd2 (F := F)]
  have h19 : 0 ≤ A := by linarith [Real.log_nonneg one_le_two, one_le_oneAdd2 (F := F)]
  have h20 : ∀ w, e w ≤ A := fun w => by
    simp only [he, h18]
    linarith [h11 w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    simp only [he, h18, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, x2]
    nlinarith [mul_le_mul_of_nonneg_left h16 (by linarith : (0 : ℝ) ≤ d)]
  have h22 : ∀ w, -(d * A) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v)
      (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤ ∑ v : InfinitePlace F, v.mult * A :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h20 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) h19)
    rw [← Finset.sum_mul, x2] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    rcases le_or_gt 0 (e w) with x5 | x5
    · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) h19]
    · nlinarith
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ x3, mul_ne_zero ?_ hu0, fun w => ?_⟩
  · exact_mod_cast h15.ne'
  rw [abs_le]
  constructor <;> nlinarith [h22 w, h20 w]

theorem logMax_field_le_mul (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) :
    ∃ N : ℕ, (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L →
        (∀ g, Arithmetic2.NSFactPrimeField.logMaxOne (c g) ≤ L) →
        (∀ a, Arithmetic2.NSFactPrimeField.logMaxOne ((specialize c f).coeff a) ≤ N * L) ∧
          ∀ x : α → 𝓞 F, (∀ l, Arithmetic2.NSFactPrimeField.logMaxOne (x l) ≤ L) →
            Arithmetic2.NSFactPrimeField.logMaxOne (field3 c x f) ≤ N * L := by
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈Arithmetic2.logPlus k⌉₊, fun R _ c => ?_, fun F _ _ c L hL _ => ⟨fun a => ?_, ?_⟩⟩
    · rw [specialize_mvPolynomial_eq, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · rw [specialize_mvPolynomial_eq, MvPolynomial.coeff_C]
      split_ifs
      · exact logMax_le_logPlus_mul k hL
      · rw [logMax_zero_eq_zero]
        positivity
    · simpa [field3] using fun _ _ => logMax_le_logPlus_mul (F := F) k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, fun R _ c => ?_, fun F _ _ c L hL hc => ⟨fun a => ?_, fun x hx => ?_⟩⟩
    · rw [specialize_add_eq_specialize]
      have := hd₁ R c
      have := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · rw [specialize_add_eq_specialize, AddMonoidAlgebra.coeff_add]
      exact logMax_add_le_add ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
    · rw [map_add]
      exact logMax_add_le_add ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    refine ⟨N + 1, fun R _ c => ?_, fun F _ _ c L hL hc => ⟨fun a => ?_, fun x hx => ?_⟩⟩
    · rcases i with g | l
      · rw [specialize_mul_inl_eq]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        exact Nat.le_succ_of_le (hd R c)
      · rw [specialize_mul_inr_eq]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add (hd R c) (mvPolynomial_totalDegree_le_one l))
    · rcases i with g | l
      · rw [specialize_mul_inl_eq, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
        exact logMax_mul_le_add ((hs F c L hL hc).1 a) (hc g)
      · rw [specialize_mul_inr_eq, MvPolynomial.coeff_mul_X']
        split_ifs
        · refine ((hs F c L hL hc).1 _).trans ?_
          push_cast
          linarith
        · rw [logMax_zero_eq_zero]
          positivity
    · rw [map_mul]
      rcases i with g | l
      · simpa [field3] using logMax_mul_le_add ((hs F c L hL hc).2 x hx) (hc g)
      · simpa [field3] using logMax_mul_le_add ((hs F c L hL hc).2 x hx) (hx l)

theorem fieldNumber36 : FieldNumberFieldFintypeImpExists := by
  intro F ι _ _ _ x
  classical
  choose n hn hy x2 hw using fun i => zero_lt_and_exists (x i)
  choose y₀ hy₀ using hy
  set H := ∑ i, ht (x i)
  have h8 : ∀ i, 0 ≤ ht (x i) :=
    fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ H :=
    fun i => Finset.single_le_sum (fun j _ => h8 j) (Finset.mem_univ i)
  have h6 : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have h9 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * H := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => x2 i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := fun i => by
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, h6, h9,
    fun i => ⟨hyx i, ?_⟩⟩
  have h10 : 0 ≤ 2 * finrank ℚ F * H := by
    have : 0 ≤ H := Finset.sum_nonneg fun j _ => h8 j
    positivity
  rw [logMax_le_iff_infinitePlace_le_exp _ h10]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have h11 : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * H) :=
    (Real.log_le_iff_le_exp (by exact_mod_cast h6)).1 h9
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * H) := by
    have h := (hw i w).trans (mul_le_mul_of_nonneg_left (hH i) (Nat.cast_nonneg _))
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * H) * Real.exp (finrank ℚ F * H) :=
        mul_le_mul h11 hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * finrank ℚ F * H) := by rw [← Real.exp_add]; ring_nf

end ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize
