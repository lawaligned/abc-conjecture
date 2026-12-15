import Arithmetic.ExplicitBounds.Zero.HeightResidueShort

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V MvPolynomial NumberField
open Arithmetic2.NSFactPrimeField (logMaxOne)
open Arithmetic2.V.EffectiveForm (Bounded2)

section Monomial
variable {γ α : Type}

private lemma specialize_pow_mul_eq_elim_eq_gt {R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (p : MvPolynomial (γ ⊕ α) ℤ) :
    NSDominates.FieldCharImpAlgOfSize.specialize c (X i ^ e * p) = Sum.elim
        (fun j => C (c j)) X i ^ e * NSDominates.FieldCharImpAlgOfSize.specialize c p := by
  simp [NSDominates.FieldCharImpAlgOfSize.specialize]

private lemma specialize_sum_mem_eq {R ι : Type} [CommRing R] (c : γ → R) (s : Finset ι)
    (p : ι → MvPolynomial (γ ⊕ α) ℤ) : NSDominates.FieldCharImpAlgOfSize.specialize c (∑ i ∈ s, p i) = ∑ i ∈ s,
        NSDominates.FieldCharImpAlgOfSize.specialize c (p i) :=
  map_sum _ _ _

private lemma specialize_monomial_totalDegree_le_degree {R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (NSDominates.FieldCharImpAlgOfSize.specialize c (monomial s k)).totalDegree ≤
        s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', NSDominates.FieldCharImpAlgOfSize.specialize, aeval_C, MvPolynomial.algebraMap_apply,
        totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specialize_pow_mul_eq_elim_eq_gt, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

variable {F : Type} [Field F] [NumberField F]

private lemma specialize_monomial_coeff_le (c : γ → 𝓞 F) {H : ℝ} (hH : 1 ≤ H)
    (hc : ∀ j, house (c j : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) (a : α →₀ ℕ) :
    house ((NSDominates.FieldCharImpAlgOfSize.specialize c (monomial s k)).coeff a : F) ≤ |(k : ℝ)| * H ^ s.degree :=
        by
  classical
  induction s using Finsupp.induction generalizing a with
  | zero =>
    rw [monomial_zero', NSDominates.FieldCharImpAlgOfSize.specialize, aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp
    · simp [house]
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specialize_pow_mul_eq_elim_eq_gt, map_add, Finsupp.degree_single, pow_add]
    have hk : 0 ≤ |(k : ℝ)| * H ^ s.degree := by positivity
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, coeff_C_mul]
      push_cast
      calc _ ≤ house (c j : F) ^ e * house ((NSDominates.FieldCharImpAlgOfSize.specialize c (monomial s k)).coeff a :
            F) :=
            (house_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
        _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
            mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hc j) e) (ih a) (house_nonneg _)
              (by positivity)
        _ = _ := by ring
    · rw [Sum.elim_inr, X_pow_eq_monomial, coeff_monomial_mul']
      have h6 : 1 ≤ H ^ e := one_le_pow₀ hH
      split_ifs
      · rw [one_mul]
        nlinarith [ih (a - Finsupp.single l e)]
      · simpa [house] using by positivity

private lemma field_monomial_le_abs (c : γ → 𝓞 F) (x : α → 𝓞 F) {H : ℝ}
    (fn94 : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) :
    house (field3 c x (monomial s k) : F) ≤ |(k : ℝ)| * H ^ s.degree := by
  induction s using Finsupp.induction with
  | zero => simp [field3]
  | single_add i e s _ _ ih =>
    have hX : field3 c x (X i) = Sum.elim c x i := by simp [field3]
    rw [monomial_single_add, map_mul, map_pow, hX, map_add, Finsupp.degree_single, pow_add]
    push_cast
    calc _ ≤ house ((Sum.elim c x i : 𝓞 F) : F) ^ e *
          house (field3 c x (monomial s k) : F) :=
          (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
      _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
          mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (fn94 i) e) ih (house_nonneg _)
            (pow_nonneg ((house_nonneg _).trans (fn94 i)) e)
      _ = _ := by ring

end Monomial

private lemma sum_mem_support_le {σ : Type} {f : MvPolynomial σ ℤ} {g : ℕ} (hf : Bounded2 g f)
    {H : ℝ} (hH : 1 ≤ H) (t : (σ →₀ ℕ) → ℝ)
    (ht : ∀ s ∈ f.support, t s ≤ |(f.coeff s : ℝ)| * H ^ s.degree) :
    ∑ s ∈ f.support, t s ≤ 2 ^ g * H ^ g := by
  calc ∑ s ∈ f.support, t s ≤ ∑ s ∈ f.support, |(f.coeff s : ℝ)| * H ^ g :=
        Finset.sum_le_sum fun s hs => (ht s hs).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hH ((le_totalDegree hs).trans hf.1)) (abs_nonneg _)
    _ = ((∑ s ∈ f.support, (f.coeff s).natAbs : ℕ) : ℝ) * H ^ g := by
        rw [← Finset.sum_mul]
        push_cast
        simp [Nat.cast_natAbs]
    _ ≤ 2 ^ g * H ^ g := by
        gcongr
        exact_mod_cast hf.2

variable {F : Type} [Field F] [NumberField F]

private lemma le_exp4 {y : 𝓞 F} {L : ℝ} (h : logMaxOne y ≤ L) :
    house (y : F) ≤ Real.exp L := by
  have hpos : 0 < max 1 (house (y : F)) := lt_max_of_lt_left one_pos
  calc house (y : F) ≤ max 1 (house (y : F)) := le_max_right _ _
    _ = Real.exp (logMaxOne y) := (Real.exp_log hpos).symm
    _ ≤ Real.exp L := Real.exp_le_exp.mpr h

private lemma mul_le20 {a : ℕ} {G G' : ℕ → ℕ} (hGG' : Pred28 a G G') (g : ℕ) :
    2 * g ≤ G' g := by
  have h6 : ∀ b, (b + 2) ^ 2 ≤ G b := fun b =>
    (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega)
      (by nlinarith [Nat.zero_le a] : 2 ≤ (a + 10) ^ 2)).trans (hGG'.1.2 b))
  have hlt : ∀ b, b ≤ G b := fun b => (by nlinarith : b ≤ (b + 2) ^ 2).trans (h6 b)
  have fn99 : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (hlt _)
  calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ G g := h6 g
    _ ≤ G (G^[8] g) := hGG'.1.1 (fn99 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := hGG'.2 g

private lemma logMax_le5 {a : ℕ} {G G' : ℕ → ℕ} (hGG' : Pred28 a G G') {g : ℕ} {L : ℝ}
    (hL : 1 ≤ L)
    {y : 𝓞 F} (h : house (y : F) ≤ 2 ^ g * Real.exp L ^ g) : logMaxOne y ≤ G' g * L := by
  have hB : 1 ≤ (2 : ℝ) ^ g * Real.exp L ^ g :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (Real.one_le_exp (by linarith)))
  have h6 : Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) = g * Real.log 2 + g * L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos
    linarith
  have hG : (2 * g : ℝ) ≤ G' g := by exact_mod_cast mul_le20 hGG' g
  calc logMaxOne y ≤ Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)
    _ = g * Real.log 2 + g * L := h6
    _ ≤ 2 * g * L := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    _ ≤ G' g * L := mul_le_mul_of_nonneg_right hG (by linarith)

theorem HeightResidueShort.predImp_mvPolynomial : PredImpStructure NSAddCardAdd.MvPolynomialBounded2ImpCommRingImp := by
  classical
  intro a G G' hGG' γ α f g hf
  refine ⟨fun R _ c => ?_, fun F _ _ c L hL hc => ?_⟩
  · rw [f.as_sum, specialize_sum_mem_eq]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    exact (specialize_monomial_totalDegree_le_degree c s _).trans ((le_totalDegree hs).trans hf.1)
  have hH : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
  refine ⟨fun a => logMax_le5 hGG' hL ?_, fun x hx => logMax_le5 hGG' hL ?_⟩
  · rw [f.as_sum, specialize_sum_mem_eq, coeff_sum]
    push_cast
    exact (house_sum_le_sum_house _ _).trans (sum_mem_support_le hf hH _ fun s _ =>
      specialize_monomial_coeff_le c hH (fun j => le_exp4 (hc j)) s _ a)
  · rw [f.as_sum, map_sum]
    push_cast
    have fn94 : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ Real.exp L := fun i =>
      le_exp4 (by cases i <;> simp [hc, hx])
    exact (house_sum_le_sum_house _ _).trans (sum_mem_support_le hf hH _ fun s _ =>
      field_monomial_le_abs c x fn94 s _)

end ExplicitBounds2.NS393.Zero4
