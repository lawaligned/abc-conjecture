import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa7
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSSumMemAdd
open Arithmetic2
open _root_.NumberField Arithmetic2 MvPolynomial

variable {F : Type} [Field F] [NumberField F]

theorem zero_le11 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

theorem zero_eq_zero12 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

theorem one_le_one2 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

theorem add_le_add4 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y :
    F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

theorem mul_le_mul2 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y :
    F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem sub_eq (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

theorem le_abs2 (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ |(M : ℝ)| := by
  rw [show (((M : 𝓞 F)) : F) = (M : F) from map_intCast (algebraMap (𝓞 F) F) M]
  unfold house
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun φ => ?_
  simp [NumberField.canonicalEmbedding.apply_at]

theorem le83 (n : ℕ) : house (((n : 𝓞 F) : F)) ≤ n := by
  have h := le_abs2 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  simpa using h

section Poly
variable {σ : Type}

def sumMemSupport5 (p : MvPolynomial σ (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem zero_le_sumMem3 (p : MvPolynomial σ (𝓞 F)) : 0 ≤ sumMemSupport5 p :=
  Finset.sum_nonneg fun _ _ => zero_le11 _

theorem sumMem_eq_sum_mem2 (p : MvPolynomial σ (𝓞 F)) {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆
    s) :
    sumMemSupport5 p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  unfold sumMemSupport5
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, zero_eq_zero12]

theorem coeff_le_sumMem3 (p : MvPolynomial σ (𝓞 F)) (m : σ →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ sumMemSupport5 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => house ((p.coeff m : 𝓞 F) : F))
      (fun _ _ => zero_le11 _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, zero_eq_zero12]
    exact zero_le_sumMem3 p

theorem sumMem_zero_mvPolynomial_eq : sumMemSupport5 (0 : MvPolynomial σ (𝓞 F)) = 0 := by
  simp [sumMemSupport5]

theorem sumMem_monomial_eq4 (m : σ →₀ ℕ) (c : 𝓞 F) : sumMemSupport5 (MvPolynomial.monomial m
    c) = house (c : F) := by
  classical
  rw [sumMem_eq_sum_mem2 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem sumMem_mvPolynomial_eq2 (c : 𝓞 F) : sumMemSupport5 (C c : MvPolynomial σ (𝓞 F)) = house (c : F) := by
  rw [MvPolynomial.C_apply, sumMem_monomial_eq4]

theorem sumMem_one_mvPolynomial_le : sumMemSupport5 (1 : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, sumMem_mvPolynomial_eq2]
  exact one_le_one2

theorem sumMem_mvPolynomial_le_one2 (v : σ) : sumMemSupport5 (X v : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [MvPolynomial.X, sumMem_monomial_eq4]
  exact one_le_one2

theorem sumMem_add_le_sumMem_add_sumMem (p q : MvPolynomial σ (𝓞 F)) : sumMemSupport5 (p +
    q) ≤ sumMemSupport5 p + sumMemSupport5 q := by
  classical
  rw [sumMem_eq_sum_mem2 (p + q) MvPolynomial.support_add,
    sumMem_eq_sum_mem2 p Finset.subset_union_left, sumMem_eq_sum_mem2 q
        Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact add_le_add4 _ _

theorem sumMem_sub_eq_sumMem2 (p : MvPolynomial σ (𝓞 F)) : sumMemSupport5 (-p) = sumMemSupport5 p := by
  unfold sumMemSupport5
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_neg, sub_eq]

theorem sumMem_sub_le_sumMem (p q : MvPolynomial σ (𝓞 F)) : sumMemSupport5 (p -
    q) ≤ sumMemSupport5 p + sumMemSupport5 q := by
  rw [sub_eq_add_neg, ← sumMem_sub_eq_sumMem2 q]
  exact sumMem_add_le_sumMem_add_sumMem _ _

theorem sumMem_sum_mem_le4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    sumMemSupport5 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sumMemSupport5 (f i) :=
  Finset.le_sum_of_subadditive sumMemSupport5 sumMem_zero_mvPolynomial_eq.le sumMem_add_le_sumMem_add_sumMem s f

theorem sumMem_mul_le_sumMem (p q : MvPolynomial σ (𝓞 F)) : sumMemSupport5 (p *
    q) ≤ sumMemSupport5 p * sumMemSupport5 q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  calc sumMemSupport5 (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
         q.coeff b))
      ≤ ∑ a ∈ p.support, sumMemSupport5 (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
          q.coeff b)) :=
        sumMem_sum_mem_le4 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house ((p.coeff a : 𝓞 F) : F) * house ((q.coeff b : 𝓞 F)
        : F) := by
        refine Finset.sum_le_sum fun a _ => (sumMem_sum_mem_le4 _ _).trans (Finset.sum_le_sum fun
            b _ => ?_)
        rw [sumMem_monomial_eq4]
        exact mul_le_mul2 _ _
    _ = sumMemSupport5 p * sumMemSupport5 q := by
        unfold sumMemSupport5
        rw [Finset.sum_mul_sum]

theorem sumMem_prod_mem_le2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    sumMemSupport5 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, sumMemSupport5 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sumMem_one_mvPolynomial_le
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (sumMem_mul_le_sumMem _ _).trans (mul_le_mul_of_nonneg_left ih (zero_le_sumMem3 _))

theorem sumMem_pow_le_sumMem2 (p : MvPolynomial σ (𝓞 F)) (n : ℕ) : sumMemSupport5 (p ^
    n) ≤ sumMemSupport5 p ^ n := by
  induction n with
  | zero => simpa using sumMem_one_mvPolynomial_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (sumMem_mul_le_sumMem _ _).trans (mul_le_mul_of_nonneg_right ih (zero_le_sumMem3 _))

theorem sumMem_smul_le_sumMem (u : ℤˣ) (p : MvPolynomial σ (𝓞 F)) : sumMemSupport5 (u •
    p) ≤ sumMemSupport5 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact le_of_eq (by rw [one_smul])
  · exact le_of_eq (by rw [Units.neg_smul, one_smul, sumMem_sub_eq_sumMem2])

theorem sumMem_det_le_card_factorial_mul_pow {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ (𝓞 F))) {B : ℝ} (hB : ∀ i j, sumMemSupport5 (M i j) ≤ B) :
    sumMemSupport5 M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc sumMemSupport5 (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm n, sumMemSupport5 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := sumMem_sum_mem_le4 _ _
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => (sumMem_smul_le_sumMem _ _).trans ?_
        refine (sumMem_prod_mem_le2 _ _).trans ?_
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => zero_le_sumMem3 _) (fun i _ => hB _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end Poly

theorem det_le_card_factorial_mul_pow_card {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (𝓞 F)) {B : ℝ}
    (hB : ∀ i j, house ((A i j : 𝓞 F) : F) ≤ B) :
    house ((A.det : 𝓞 F) : F) ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  have h := sumMem_det_le_card_factorial_mul_pow (σ := Empty) ((MvPolynomial.C : 𝓞 F →+* MvPolynomial Empty (𝓞
      F)).mapMatrix A)
    (B := B) (fun i j => by
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, sumMem_mvPolynomial_eq2]; exact hB i j)
  rwa [← RingHom.map_det, sumMem_mvPolynomial_eq2] at h

theorem zero_le_logMax3 (x : 𝓞 F) : 0 ≤ NSFactPrimeField.logMaxOne x := Real.log_nonneg (le_max_left _ _)

theorem max_one_eq_exp (x : 𝓞 F) : max 1 (house (x : F)) = Real.exp (NSFactPrimeField.logMaxOne x) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem le_exp_logMax3 (x : 𝓞 F) : house (x : F) ≤ Real.exp (NSFactPrimeField.logMaxOne x) :=
  (max_one_eq_exp x) ▸ le_max_right _ _

theorem logMax_le5 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) (h : house (x : F) ≤ Real.exp
    L) : NSFactPrimeField.logMaxOne x ≤ L := by
  unfold NSFactPrimeField.logMaxOne
  rw [← Real.log_exp L]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hL) h)

theorem logMax_zero_eq_zero : NSFactPrimeField.logMaxOne (0 : 𝓞 F) = 0 := by
  unfold NSFactPrimeField.logMaxOne
  rw [zero_eq_zero12, max_eq_left zero_le_one, Real.log_one]

theorem logMax_mul_le_logMax_add_logMax (x y : 𝓞 F) : NSFactPrimeField.logMaxOne (x * y) ≤ NSFactPrimeField.logMaxOne x + NSFactPrimeField.logMaxOne y := by
  refine logMax_le5 _ (add_nonneg (zero_le_logMax3 x) (zero_le_logMax3 y)) ?_
  rw [Real.exp_add]
  exact (mul_le_mul2 x y).trans (mul_le_mul (le_exp_logMax3 x) (le_exp_logMax3 y)
    (zero_le11 y) (Real.exp_pos _).le)

theorem logMax_pow_le_mul_logMax (x : 𝓞 F) (n : ℕ) : NSFactPrimeField.logMaxOne (x ^ n) ≤ n * NSFactPrimeField.logMaxOne x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact logMax_le5 _ le_rfl (by rw [Real.exp_zero]; exact one_le_one2)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (logMax_mul_le_logMax_add_logMax _ _).trans (by linarith)

theorem logMax_prod_mem_le_sum_mem_logMax {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : NSFactPrimeField.logMaxOne (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, NSFactPrimeField.logMaxOne (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact logMax_le5 _ le_rfl (by rw [Real.exp_zero]; exact one_le_one2)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (logMax_mul_le_logMax_add_logMax _ _).trans (by linarith)

theorem zero_le_logPlus2 (M : ℤ) : 0 ≤ Arithmetic2.logPlus M := Real.log_nonneg (le_max_left _ _)

theorem max_one_abs_eq (M : ℤ) : max 1 |(M : ℝ)| = Real.exp (Arithmetic2.logPlus M) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem log_abs_le_logPlus (M : ℤ) : Real.log |(M : ℝ)| ≤ Arithmetic2.logPlus M := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa using zero_le_logPlus2 0
  · exact Real.log_le_log (abs_pos.2 (by exact_mod_cast hM)) (le_max_right _ _)

theorem logPlus_mul_le_logPlus_add_logPlus (M M' : ℤ) : Arithmetic2.logPlus (M * M') ≤ Arithmetic2.logPlus M + Arithmetic2.logPlus M' := by
  unfold Arithmetic2.logPlus
  rw [← Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))

theorem logPlus_prod_mem_le_sum_mem_logPlus {ι : Type} (s : Finset ι) (f : ι → ℤ) : Arithmetic2.logPlus (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, Arithmetic2.logPlus (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Arithmetic2.logPlus]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (logPlus_mul_le_logPlus_add_logPlus _ _).trans (by linarith)

theorem le_exp_logPlus (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ Real.exp (Arithmetic2.logPlus M) :=
  (le_abs2 M).trans ((le_max_right _ _).trans (max_one_abs_eq M).le)

end ExplicitBounds2.SubspaceTheorem2.NSSumMemAdd
