import Arithmetic.ExplicitBounds.NSOneAlgebraMap.Eval

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module Arithmetic2.D

variable {K : Type} [Field K] [NumberField K]

private lemma log_max_one_le_logHeight₁ (c : K) :
    Real.log (max 1 (house c)) ≤ Height.logHeight₁ c := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ c‖₊)
  have h6 : house c = InfinitePlace.mk φ c := by
    rw [house_eq_sup', hφ, InfinitePlace.apply, coe_nnnorm]
  set w := InfinitePlace.mk φ
  have hw : 0 ≤ w c := by rw [h6.symm]; exact house_nonneg c
  rw [h6, ← Real.posLog_eq_log_max_one hw, NumberField.logHeight₁_eq]
  have h₁ : Real.posLog (w c) ≤ w.mult * Real.posLog (w c) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h₂ : (w.mult : ℝ) * Real.posLog (w c) ≤ ∑ v : InfinitePlace K, v.mult * Real.posLog (v c) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * Real.posLog (v c))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h₃ : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v c) := finsum_nonneg fun _ ↦ Real.posLog_nonneg
  linarith

private lemma logHeight₁_eq_finrank_mul (c : K) :
    Height.logHeight₁ c = finrank ℚ K * AbcStatement2.ht c := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  rw [AbcStatement2.ht, mul_div_cancel₀ _ hd.ne']

private lemma card_le_pow {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ field53 ∈ G.support, field53 0 ≤ δ ∧ field53 1 ≤ δ := by
    intro field53 hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun field53 ↦ (field53 0, field53 1)) ?_ ?_
        · intro field53 hmo
          have := hle field53 hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem zero_lt_and_map (G : MvPolynomial (Fin 2) K) (δ : ℕ) (H : ℝ)
    (hδ : G.totalDegree ≤ δ)
    (hH : ∀ m, AbcStatement2.ht (G.coeff m) ≤ H) :
    ∃ (m : ℕ) (G₀ : MvPolynomial (Fin 2) (𝓞 K)), 0 < m ∧ G₀.map (algebraMap (𝓞 K) K) = (m : K) • G ∧
      Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H ∧
      ∀ field53, Real.log (max 1 (house ((G₀.coeff field53 : 𝓞 K) : K))) ≤
          2 * finrank ℚ K * (δ + 1) ^ 2 * (H + 1) := by
  choose n x2 hnle x3 using fun c : K ↦ NumberField.exists_nat_le_mulHeight₁ c
  have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have h6 : 0 ≤ H := (div_nonneg (Height.zero_le_logHeight₁ _) hd).trans (hH 0)
  have h8 : ∀ field53, Height.logHeight₁ (G.coeff field53) ≤ finrank ℚ K * H := fun field53 ↦ by
    rw [logHeight₁_eq_finrank_mul]; exact mul_le_mul_of_nonneg_left (hH field53) hd
  have h9 : ∀ c : K, Real.log (n c) ≤ Height.logHeight₁ c := fun c ↦
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (x2 c))) (hnle c)
  set m := ∏ field53 ∈ G.support, n (G.coeff field53) with hm
  have hm0 : 0 < m := Finset.prod_pos fun field53 _ ↦ Nat.pos_of_ne_zero (x2 _)
  have hint : ∀ field53, IsIntegral ℤ ((m : K) * G.coeff field53) := by
    intro field53
    by_cases hmo : field53 ∈ G.support
    · rw [hm, ← Finset.mul_prod_erase _ _ hmo, Nat.cast_mul, mul_comm ((n (G.coeff field53) : ℕ) : K),
          mul_assoc]
      exact (isIntegral_natCast _).mul (x3 _)
    · rw [MvPolynomial.notMem_support_iff.mp hmo, mul_zero]; exact isIntegral_zero
  let a : (Fin 2 →₀ ℕ) → 𝓞 K := fun field53 ↦ ⟨(m : K) * G.coeff field53, hint field53⟩
  have ha : ∀ field53, ((a field53 : 𝓞 K) : K) = m * G.coeff field53 := fun _ ↦ rfl
  clear_value a
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ field53 ∈ G.support, MvPolynomial.monomial field53 (a field53)
  have hG₀ : ∀ field53, ((G₀.coeff field53 : 𝓞 K) : K) = m * G.coeff field53 := by
    intro field53
    rw [MvPolynomial.coeff_sum]
    by_cases hmo : field53 ∈ G.support
    · rw [Finset.sum_eq_single_of_mem field53 hmo fun b _ hb ↦ by simp [MvPolynomial.coeff_monomial, hb]]
      simp [MvPolynomial.coeff_monomial, ha]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
          simp [MvPolynomial.coeff_monomial, ne_of_mem_of_not_mem hb hmo],
        MvPolynomial.notMem_support_iff.mp hmo, mul_zero]
      rfl
  have h10 : Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H :=
    calc Real.log m = ∑ field53 ∈ G.support, Real.log (n (G.coeff field53)) := by
          rw [hm, Nat.cast_prod, Real.log_prod]
          exact fun field53 _ ↦ Nat.cast_ne_zero.mpr (x2 _)
      _ ≤ ∑ x4 ∈ G.support, finrank ℚ K * H :=
          Finset.sum_le_sum fun field53 _ ↦ (h9 _).trans (h8 field53)
      _ = G.support.card * (finrank ℚ K * H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((δ + 1) ^ 2 : ℕ) * (finrank ℚ K * H) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_pow G hδ)) (mul_nonneg hd h6)
      _ = finrank ℚ K * (δ + 1) ^ 2 * H := by push_cast; ring
  refine ⟨m, G₀, hm0, ?_, h10, fun field53 ↦ ?_⟩
  · ext field53
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    exact hG₀ field53
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    have hh := house_nonneg (G.coeff field53)
    have hmax : max 1 ((m : ℝ) * house (G.coeff field53)) ≤ m * max 1 (house (G.coeff field53)) :=
      max_le (by nlinarith [le_max_left 1 (house (G.coeff field53))])
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    have h11 : Real.log (max 1 ((m : ℝ) * house (G.coeff field53))) ≤
        Real.log m + Real.log (max 1 (house (G.coeff field53))) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (by positivity) hmax
    have hc := (log_max_one_le_logHeight₁ (G.coeff field53)).trans (h8 field53)
    have hδ1 : (1 : ℝ) ≤ (δ + 1) ^ 2 := one_le_pow₀
        (by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)])
    have h14 : finrank ℚ K * H ≤ finrank ℚ K * (δ + 1) ^ 2 * H := by
      nlinarith [mul_nonneg hd h6]
    rw [hG₀, house_nat_mul]
    nlinarith [mul_nonneg (mul_nonneg hd (by positivity : (0 : ℝ) ≤ (δ + 1) ^ 2)) zero_le_one]

end ExplicitBounds2.NSOneAlgebraMap
