import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FinrankAlgebraicNumbers2Def

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K]

def sumMemSupportSumMem (P : (𝓞 K)[X][X]) : ℝ :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K)

section Sec2
variable {R : Type*} [Semiring R] (f : R → ℝ)

private def sumMemSupportCoeff (p : R[X]) : ℝ := ∑ j ∈ p.support, f (p.coeff j)

variable {f}

private theorem sumMem_eq_sum_mem_coeff2 (h0 : f 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    sumMemSupportCoeff f p = ∑ j ∈ s, f (p.coeff j) :=
  Finset.sum_subset hs fun _ _ hj => by rw [notMem_support_iff.mp hj, h0]

private theorem zero_le_sumMem (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : 0 ≤ sumMemSupportCoeff f p :=
  Finset.sum_nonneg fun _ _ => hnn _

private theorem coeff_le_sumMem (h0 : f 0 = 0) (hnn : ∀ a, 0 ≤ f a) (p : R[X]) (j : ℕ) :
    f (p.coeff j) ≤ sumMemSupportCoeff f p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (f := fun i => f (p.coeff i)) (fun i _ => hnn _) hj
  · rw [notMem_support_iff.mp hj, h0]
    exact zero_le_sumMem hnn p

private theorem sumMem_zero_eq_zero : sumMemSupportCoeff f (0 : R[X]) = 0 := by
  simp [sumMemSupportCoeff]

private theorem sumMem_monomial_eq2 (h0 : f 0 = 0) (n : ℕ) (c : R) : sumMemSupportCoeff f (monomial n c) =
    f c := by
  rw [sumMem_eq_sum_mem_coeff2 h0 (support_monomial_subset n c), Finset.sum_singleton,
      coeff_monomial_same]

private theorem add_add3 (h0 : f 0 = 0) (h6 : ∀ a b, f (a + b) ≤ f a + f b) (p q : R[X]) :
    sumMemSupportCoeff f (p + q) ≤ sumMemSupportCoeff f p + sumMemSupportCoeff f q := by
  rw [sumMem_eq_sum_mem_coeff2 h0 (support_add (p := p) (q := q)),
    sumMem_eq_sum_mem_coeff2 h0 (Finset.subset_union_left (s₂ := q.support)),
    sumMem_eq_sum_mem_coeff2 h0 (Finset.subset_union_right (s₁ := p.support)),
        ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_add]; exact h6 _ _

private theorem sum_mem_sum_mem2 (h0 : f 0 = 0) (h6 : ∀ a b, f (a + b) ≤ f a + f b) {ι : Type*}
    (s : Finset ι) (g : ι → R[X]) : sumMemSupportCoeff f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, sumMemSupportCoeff f (g i) :=
  Finset.le_sum_of_subadditive (sumMemSupportCoeff f) sumMem_zero_eq_zero.le (add_add3 h0 h6) s g

private theorem sumMem_mul_le_sumMem2 (h0 : f 0 = 0) (h6 : ∀ a b, f (a + b) ≤ f a + f b)
    (hmul : ∀ a b, f (a * b) ≤ f a * f b) (p q : R[X]) :
    sumMemSupportCoeff f (p * q) ≤ sumMemSupportCoeff f p * sumMemSupportCoeff f q := by
  calc sumMemSupportCoeff f (p * q)
      = sumMemSupportCoeff f (∑ i ∈ p.support, ∑ j ∈ q.support,
          monomial (i + j) (p.coeff i * q.coeff j)) := by
        rw [mul_eq_sum_sum]; rfl
    _ ≤ ∑ i ∈ p.support, sumMemSupportCoeff f (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) :=
        sum_mem_sum_mem2 h0 h6 _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, sumMemSupportCoeff f (monomial (i + j) (p.coeff i * q.coeff j)) :=
        Finset.sum_le_sum fun i _ => sum_mem_sum_mem2 h0 h6 _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, f (p.coeff i) * f (q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [sumMem_monomial_eq2 h0]; exact hmul _ _
    _ = sumMemSupportCoeff f p * sumMemSupportCoeff f q := by rw [sumMemSupportCoeff, sumMemSupportCoeff, Finset.sum_mul_sum]

private theorem smul_le_mul (h0 : f 0 = 0) (h6 : ∀ a b, f (a + b) ≤ f a + f b) (m : ℕ) (a : R) :
    f (m • a) ≤ m * f a := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    linarith [h6 (m • a) a]

private theorem sumMem_derivative_le_natDegree (h0 : f 0 = 0) (h6 : ∀ a b, f (a + b) ≤ f a + f b)
    (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : sumMemSupportCoeff f (derivative p) ≤ p.natDegree * sumMemSupportCoeff f p := by
  calc sumMemSupportCoeff f (derivative p)
      = sumMemSupportCoeff f (∑ n ∈ p.support, C (p.coeff n * n) * X ^ (n - 1)) := by
        rw [derivative_apply]; rfl
    _ ≤ ∑ n ∈ p.support, sumMemSupportCoeff f (C (p.coeff n * n) * X ^ (n - 1)) := sum_mem_sum_mem2 h0 h6 _ _
    _ ≤ ∑ n ∈ p.support, (p.natDegree : ℝ) * f (p.coeff n) := Finset.sum_le_sum fun n hn => by
        rw [C_mul_X_pow_eq_monomial, sumMem_monomial_eq2 h0, ← nsmul_eq_mul']
        exact (smul_le_mul h0 h6 n _).trans <| mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_natDegree_of_mem_supp n hn)) (hnn _)
    _ = p.natDegree * sumMemSupportCoeff f p := by rw [sumMemSupportCoeff, Finset.mul_sum]

end Sec2

private def theoremZeroEq (a : 𝓞 K) : ℝ := house (a : K)

private theorem theoremZero_zero_eq_zero : theoremZeroEq (0 : 𝓞 K) = 0 := by
  simp [theoremZeroEq, house]

private theorem zero_le_theoremZero (a : 𝓞 K) : 0 ≤ theoremZeroEq a := house_nonneg _

private theorem theoremZero_add_le_theoremZero (a b : 𝓞 K) : theoremZeroEq (a + b) ≤ theoremZeroEq a + theoremZeroEq b := by
  simpa [theoremZeroEq] using house_add_le (a : K) b

private theorem theoremZero_mul_le_theoremZero (a b : 𝓞 K) : theoremZeroEq (a * b) ≤ theoremZeroEq a * theoremZeroEq b := by
  simpa [theoremZeroEq] using house_mul_le (a : K) b

private def sumMemTheoremZeroTheorem (p : (𝓞 K)[X]) : ℝ := sumMemSupportCoeff theoremZeroEq p

private theorem sumMem_zero_eq_zero4 : sumMemTheoremZeroTheorem (0 : (𝓞 K)[X]) = 0 := sumMem_zero_eq_zero

private theorem zero_le_sumMem11 (p : (𝓞 K)[X]) : 0 ≤ sumMemTheoremZeroTheorem p :=
  zero_le_sumMem zero_le_theoremZero p

private theorem sumMem_add_le_sumMem3 (p q : (𝓞 K)[X]) :
    sumMemTheoremZeroTheorem (p + q) ≤ sumMemTheoremZeroTheorem p + sumMemTheoremZeroTheorem q :=
  add_add3 theoremZero_zero_eq_zero theoremZero_add_le_theoremZero p q

private theorem sumMem_mul_le_sumMem4 (p q : (𝓞 K)[X]) :
    sumMemTheoremZeroTheorem (p * q) ≤ sumMemTheoremZeroTheorem p * sumMemTheoremZeroTheorem q :=
  sumMem_mul_le_sumMem2 theoremZero_zero_eq_zero theoremZero_add_le_theoremZero theoremZero_mul_le_theoremZero p q

private theorem sumMem_eq_sumMem2 (P : (𝓞 K)[X][X]) : sumMemSupportSumMem P = sumMemSupportCoeff sumMemTheoremZeroTheorem P := rfl

theorem zero_le_sumMem10 (P : (𝓞 K)[X][X]) : 0 ≤ sumMemSupportSumMem P :=
  zero_le_sumMem zero_le_sumMem11 P

theorem coeff_le_sumMem4 (P : (𝓞 K)[X][X]) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ sumMemSupportSumMem P :=
  (coeff_le_sumMem theoremZero_zero_eq_zero zero_le_theoremZero (P.coeff i) j).trans
    ((coeff_le_sumMem sumMem_zero_eq_zero4 zero_le_sumMem11 P i).trans_eq (sumMem_eq_sumMem2 P).symm)

theorem sumMem_eq_sum_mem5 (p : (𝓞 K)[X]) :
    sumMemSupportSumMem (C p) = ∑ j ∈ p.support, house ((p.coeff j : 𝓞 K) : K) := by
  rw [sumMem_eq_sumMem2, ← monomial_zero_left, sumMem_monomial_eq2 sumMem_zero_eq_zero4]
  rfl

theorem sumMem_add_le_sumMem_add_sumMem4 (P Q : (𝓞 K)[X][X]) : sumMemSupportSumMem (P + Q) ≤ sumMemSupportSumMem P + sumMemSupportSumMem Q :=
  add_add3 sumMem_zero_eq_zero4 sumMem_add_le_sumMem3 P Q

theorem sumMem_mul_le_sumMem_mul_sumMem4 (P Q : (𝓞 K)[X][X]) : sumMemSupportSumMem (P * Q) ≤ sumMemSupportSumMem P * sumMemSupportSumMem Q :=
  sumMem_mul_le_sumMem2 sumMem_zero_eq_zero4 sumMem_add_le_sumMem3 sumMem_mul_le_sumMem4 P Q

theorem sumMem_pow_le_sumMem_pow (P : (𝓞 K)[X][X]) (n : ℕ) : sumMemSupportSumMem (P ^ n) ≤ max 1 (sumMemSupportSumMem P) ^ n := by
  induction n with
  | zero =>
    have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
    rw [pow_zero, pow_zero, sumMem_eq_sumMem2, ← C_1, ← monomial_zero_left,
      sumMem_monomial_eq2 sumMem_zero_eq_zero4, sumMemTheoremZeroTheorem, ← C_1, ← monomial_zero_left,
      sumMem_monomial_eq2 theoremZero_zero_eq_zero, theoremZeroEq]
    simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (sumMem_mul_le_sumMem_mul_sumMem4 _ _).trans <| mul_le_mul ih (le_max_right _ _) (zero_le_sumMem10 P)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n)

theorem sumMem_derivative_le_natDegree_mul_sumMem (P : (𝓞 K)[X][X]) :
    sumMemSupportSumMem (derivative P) ≤ P.natDegree * sumMemSupportSumMem P :=
  sumMem_derivative_le_natDegree sumMem_zero_eq_zero4 sumMem_add_le_sumMem3 zero_le_sumMem11 P

theorem sumMem_sum_eq_gt (P : (𝓞 K)[X][X]) (n : ℕ) (hn : ∀ i, (P.coeff i).natDegree ≤ n) :
    sumMemSupportSumMem (P.sum fun i p => monomial i (derivative p)) ≤ n * sumMemSupportSumMem P := by
  rw [sumMem_eq_sumMem2, sumMem_eq_sumMem2, Polynomial.sum_def]
  calc sumMemSupportCoeff sumMemTheoremZeroTheorem (∑ i ∈ P.support, monomial i (derivative (P.coeff i)))
      ≤ ∑ i ∈ P.support, sumMemSupportCoeff sumMemTheoremZeroTheorem (monomial i (derivative (P.coeff i))) :=
        sum_mem_sum_mem2 sumMem_zero_eq_zero4 sumMem_add_le_sumMem3 _ _
    _ ≤ ∑ i ∈ P.support, (n : ℝ) * sumMemTheoremZeroTheorem (P.coeff i) := Finset.sum_le_sum fun i _ => by
        rw [sumMem_monomial_eq2 sumMem_zero_eq_zero4]
        exact (sumMem_derivative_le_natDegree theoremZero_zero_eq_zero theoremZero_add_le_theoremZero zero_le_theoremZero _).trans <|
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (zero_le_sumMem11 _)
    _ = n * sumMemSupportCoeff sumMemTheoremZeroTheorem P := by rw [sumMemSupportCoeff, Finset.mul_sum]

private theorem coeff_le_exp {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : Sized P n Λ)
    (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ Real.exp Λ := by
  have hl := (h.2 i).2 j
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
  exact (le_max_right _ _).trans hl

theorem sumMem_le_add_one_pow_mul_exp {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : Sized P n Λ) :
    sumMemSupportSumMem P ≤ (n + 1) ^ 2 * Real.exp Λ := by
  rw [sumMem_eq_sumMem2, sumMem_eq_sum_mem_coeff2 sumMem_zero_eq_zero4
      (supp_subset_range (Nat.lt_succ_of_le h.1))]
  calc ∑ i ∈ Finset.range (n + 1), sumMemTheoremZeroTheorem (P.coeff i)
      ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1) * Real.exp Λ : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [sumMemTheoremZeroTheorem, sumMem_eq_sum_mem_coeff2 theoremZero_zero_eq_zero
          (supp_subset_range (Nat.lt_succ_of_le (h.2 i).1))]
        calc ∑ j ∈ Finset.range (n + 1), theoremZeroEq ((P.coeff i).coeff j)
            ≤ ∑ j ∈ Finset.range (n + 1), Real.exp Λ :=
              Finset.sum_le_sum fun j _ => coeff_le_exp h i j
          _ = (n + 1) * Real.exp Λ := by simp
    _ = (n + 1) ^ 2 * Real.exp Λ := by simp; ring

theorem sized4 {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (h8 : P.natDegree ≤ n)
    (h9 : ∀ i, (P.coeff i).natDegree ≤ n) (h : sumMemSupportSumMem P ≤ Real.exp Λ) : Sized P n Λ := by
  refine ⟨h8, fun i => ⟨h9 i, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp hΛ) ((coeff_le_sumMem4 P i j).trans h)

end ExplicitBounds2.NSOneAlgebraMap
