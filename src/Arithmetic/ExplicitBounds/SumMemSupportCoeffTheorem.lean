import Mathlib

noncomputable section

namespace ExplicitBounds2

open NumberField

section
variable {F : Type} [Field F] [NumberField F]

private theorem sub10 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

theorem zero_le11 (x : 𝓞 F) : 0 ≤ house (x : F) :=
  house_nonneg _

theorem add_le_add4 (x y : 𝓞 F) :
    house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  push_cast
  exact house_add_le _ _

theorem mul_le_mul2 (x y : 𝓞 F) :
    house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  push_cast
  exact house_mul_le _ _

theorem sub_eq (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  push_cast
  exact sub10 _

theorem zero_eq_zero3 : house (0 : F) = 0 := by
  simp [house]

theorem one_eq_one : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

end

section

theorem sub_le_add3 {F : Type} [Field F] [NumberField F] (u v : F) :
    house (u - v) ≤ house u + house v := by
  simpa only [sub_eq_add_neg, sub10] using house_add_le u (-v)

theorem sum_mem_le_card {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι)
    (f : ι → 𝓞 F) {B : ℝ} (h : ∀ i ∈ s, house ((f i : 𝓞 F) : F) ≤ B) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ s.card * B := by
  push_cast
  refine (house_sum_le_sum_house _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul s _ B h

end

section
variable {F : Type} [Field F] [NumberField F]

theorem eq165 (n : ℕ) : house (n : F) = n := by
  simpa using house_intCast (K := F) n

theorem log_max_one_eq {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem le_exp {x L : ℝ} (h : Real.log (max 1 x) ≤ L) : x ≤ Real.exp L :=
  (le_max_right 1 x).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)

theorem log_max_one_le2 {x : F} {B : ℝ} (hB : 0 ≤ B) (h : house x ≤ Real.exp B) :
    Real.log (max 1 (house x)) ≤ B :=
  (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp hB) h)

theorem log_max_one_mul (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem log_max_one_sum {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity)) ?_)
  calc house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
        refine (house_sum_le_sum_house s f).trans ?_
        simpa using Finset.sum_le_card_nsmul s _ _ fun i hi ↦ le_exp (h i hi)
    _ ≤ Real.exp s.card * Real.exp b := by
        gcongr
        linarith [Real.add_one_le_exp (s.card : ℝ)]
    _ = Real.exp (b + s.card) := by rw [← Real.exp_add, add_comm]

theorem log_max_one_add_le_add {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  simpa [Fin.sum_univ_two] using
    log_max_one_sum Finset.univ ![x, y] hb (by simp [Fin.forall_fin_two, hx, hy])

theorem log_max_one_le3 (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  rw [eq165, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp n.cast_nonneg) (by linarith [Real.add_one_le_exp (n : ℝ)])

theorem log_max_one_zero : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by
  simp [zero_eq_zero3]

theorem log_max_one_add_one_le_add (n : ℕ) :
    Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  simpa using log_max_one_le3 (F := F) (n + 1)

def sumMemSupportCoeffTheorem (p : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem zero_le_sumMem2 (p : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ sumMemSupportCoeffTheorem p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem sumMem_eq_sum_mem_coeff (p : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    sumMemSupportCoeffTheorem p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 hm]
  simp [zero_eq_zero3]

theorem coeff_le_sumMem2 (p : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ sumMemSupportCoeffTheorem p := by
  rw [sumMem_eq_sum_mem_coeff p (Finset.subset_insert m p.support)]
  exact Finset.single_le_sum (f := fun m ↦ house ((p.coeff m : 𝓞 F) : F))
    (fun _ _ ↦ house_nonneg _) (Finset.mem_insert_self m _)

theorem sumMem_zero_mvPolynomial_fin : sumMemSupportCoeffTheorem (0 : MvPolynomial (Fin 2) (𝓞 F)) = 0 := by
  simp [sumMemSupportCoeffTheorem]

theorem sumMem_monomial_eq3 (m : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    sumMemSupportCoeffTheorem (MvPolynomial.monomial m c) = house (c : F) := by
  rw [sumMem_eq_sum_mem_coeff _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem sumMem_one_mvPolynomial_fin : sumMemSupportCoeffTheorem (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, sumMem_monomial_eq3]
  simp [one_eq_one]

theorem sumMem_add_le_sumMem2 (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    sumMemSupportCoeffTheorem (p + q) ≤ sumMemSupportCoeffTheorem p + sumMemSupportCoeffTheorem q := by
  classical
  rw [sumMem_eq_sum_mem_coeff (p + q) MvPolynomial.support_add,
    sumMem_eq_sum_mem_coeff p Finset.subset_union_left,
    sumMem_eq_sum_mem_coeff q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ ↦ by simpa using add_le_add4 (p.coeff m) (q.coeff m)

theorem sumMem_sub_eq_sumMem (p : MvPolynomial (Fin 2) (𝓞 F)) :
    sumMemSupportCoeffTheorem (-p) = sumMemSupportCoeffTheorem p := by
  simp only [sumMemSupportCoeffTheorem, MvPolynomial.support_neg, MvPolynomial.coeff_neg, sub_eq]

theorem sumMem_sum_mem_le2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    sumMemSupportCoeffTheorem (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sumMemSupportCoeffTheorem (f i) :=
  Finset.le_sum_of_subadditive _ sumMem_zero_mvPolynomial_fin.le sumMem_add_le_sumMem2 s f

theorem sumMem_mul_le_sumMem3 (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    sumMemSupportCoeffTheorem (p * q) ≤ sumMemSupportCoeffTheorem p * sumMemSupportCoeffTheorem q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (sumMem_sum_mem_le2 _ _).trans ?_
  rw [sumMemSupportCoeffTheorem, sumMemSupportCoeffTheorem, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (sumMem_sum_mem_le2 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [sumMem_monomial_eq3]
  exact mul_le_mul2 _ _

theorem sumMem_prod_mem_le3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    sumMemSupportCoeffTheorem (∏ i ∈ s, f i) ≤ ∏ i ∈ s, sumMemSupportCoeffTheorem (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sumMem_one_mvPolynomial_fin
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (sumMem_mul_le_sumMem3 _ _).trans
      (mul_le_mul_of_nonneg_left ih (zero_le_sumMem2 _))

theorem sumMem_smul_le_sumMem2 (u : ℤˣ) (p : MvPolynomial (Fin 2) (𝓞 F)) :
    sumMemSupportCoeffTheorem (u • p) ≤ sumMemSupportCoeffTheorem p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, sumMem_sub_eq_sumMem]

omit [NumberField F] in
theorem card_le_add_one (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ}
    (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 2 := by
  calc p.support.card ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ (m 0, m 1)) (fun m hm ↦ ?_) fun m _ m' _ h ↦ ?_
        · have h1 := (MvPolynomial.le_totalDegree hm).trans hp
          rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two] at h1
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · ext i
          fin_cases i
          exacts [congrArg Prod.fst h, congrArg Prod.snd h]
    _ = (D + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

theorem sumMem_le_add_one (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ} {L : ℝ}
    (hp : p.totalDegree ≤ D)
    (hL : ∀ m, Real.log (max 1 (house ((p.coeff m : 𝓞 F) : F))) ≤ L) :
    sumMemSupportCoeffTheorem p ≤ ((D + 1) ^ 2 : ℕ) * Real.exp L := by
  calc sumMemSupportCoeffTheorem p ≤ p.support.card • Real.exp L :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ le_exp (hL m)
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast card_le_add_one p hp

def sumMemSupportSumMem (p : MvPolynomial (Fin 2) F) : ℝ := ∑ e ∈ p.support, house (p.coeff e)

theorem zero_le_sumMem10 (p : MvPolynomial (Fin 2) F) : 0 ≤ sumMemSupportSumMem p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem sumMem_eq_sum_mem3 (p : MvPolynomial (Fin 2) F) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    sumMemSupportSumMem p = ∑ e ∈ s, house (p.coeff e) := by
  refine Finset.sum_subset hs fun e _ he ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 he, zero_eq_zero3]

theorem coeff_le_sumMem4 (p : MvPolynomial (Fin 2) F) (e : Fin 2 →₀ ℕ) :
    house (p.coeff e) ≤ sumMemSupportSumMem p := by
  rw [sumMem_eq_sum_mem3 p (Finset.subset_insert e p.support)]
  exact Finset.single_le_sum (f := fun e ↦ house (p.coeff e)) (fun _ _ ↦ house_nonneg _)
    (Finset.mem_insert_self e _)

theorem sumMem_monomial_eq5 (e : Fin 2 →₀ ℕ) (c : F) :
    sumMemSupportSumMem (MvPolynomial.monomial e c) = house c := by
  rw [sumMem_eq_sum_mem3 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem sumMem_add_le_sumMem_add_sumMem4 (p q : MvPolynomial (Fin 2) F) :
    sumMemSupportSumMem (p + q) ≤ sumMemSupportSumMem p + sumMemSupportSumMem q := by
  classical
  rw [sumMem_eq_sum_mem3 (p + q) MvPolynomial.support_add,
    sumMem_eq_sum_mem3 p Finset.subset_union_left,
    sumMem_eq_sum_mem3 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ by simpa using house_add_le (p.coeff e) (q.coeff e)

theorem sumMem_zero_eq_zero2 : sumMemSupportSumMem (0 : MvPolynomial (Fin 2) F) = 0 := by
  simp [sumMemSupportSumMem]

theorem sumMem_sum_mem_le3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) F) :
    sumMemSupportSumMem (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sumMemSupportSumMem (f i) :=
  Finset.le_sum_of_subadditive _ sumMem_zero_eq_zero2.le sumMem_add_le_sumMem_add_sumMem4 s f

theorem sumMem_mul_le_sumMem_mul_sumMem4 (p q : MvPolynomial (Fin 2) F) :
    sumMemSupportSumMem (p * q) ≤ sumMemSupportSumMem p * sumMemSupportSumMem q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (sumMem_sum_mem_le3 _ _).trans ?_
  rw [sumMemSupportSumMem, sumMemSupportSumMem, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (sumMem_sum_mem_le3 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [sumMem_monomial_eq5]
  exact house_mul_le _ _

theorem sumMem_one_le_one : sumMemSupportSumMem (1 : MvPolynomial (Fin 2) F) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, sumMem_monomial_eq5, one_eq_one]

theorem sumMem_pow_le_sumMem_pow (p : MvPolynomial (Fin 2) F) (k : ℕ) :
    sumMemSupportSumMem (p ^ k) ≤ sumMemSupportSumMem p ^ k := by
  induction k with
  | zero => simpa using sumMem_one_le_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (sumMem_mul_le_sumMem_mul_sumMem4 _ _).trans (mul_le_mul_of_nonneg_right ih (zero_le_sumMem10 _))

theorem sumMem_mul_eq (c : F) (i : Fin 2) :
    sumMemSupportSumMem (MvPolynomial.C c * MvPolynomial.X i) = house c := by
  rw [MvPolynomial.C_mul_X_eq_monomial, sumMem_monomial_eq5]

theorem sumMem_mvPolynomial_fin_eq (i : Fin 2) : sumMemSupportSumMem (MvPolynomial.X i : MvPolynomial (Fin 2) F) = 1 := by
  rw [MvPolynomial.X, sumMem_monomial_eq5, one_eq_one]

theorem sumMem_zero_sub_mul (j : ℕ) :
    sumMemSupportSumMem (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ≤ 1 + j := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  refine (sumMem_add_le_sumMem_add_sumMem4 _ _).trans ?_
  rw [sumMem_mvPolynomial_fin_eq, sumMem_mul_eq, sub10, eq165]

theorem det_le_card_factorial_mul_pow_card {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (𝓞 F)) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ i j, house ((M i j : 𝓞 F) : F) ≤ c) :
    house ((M.det : 𝓞 F) : F) ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  have h6 : ((M.det : 𝓞 F) : F) = (M.map (algebraMap (𝓞 F) F)).det := RingHom.map_det _ M
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ ↦ ?_
  rw [canonicalEmbedding.apply_at, h6, ← place_apply]
  have := Matrix.det_le (abv := place φ) fun i j ↦ (norm_embedding_le_house _ φ).trans (h i j)
  rwa [nsmul_eq_mul] at this

theorem dvd_norm (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Ideal.absNorm_mem (Ideal.span {x})
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton, ← Int.cast_natCast,
    Int.natCast_natAbs] at h
  rcases abs_choice (Algebra.norm ℤ x) with e | e <;> rw [e] at h
  · exact h
  · simpa using h.neg_right

end

end ExplicitBounds2
