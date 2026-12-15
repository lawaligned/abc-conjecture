import Arithmetic.Roth.MulLogAdd

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2 MvPolynomial

def aevalMulZero (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F



private def mulZeroAddMulOne (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1]

private def mulZeroAdd (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C (a : ℚ) * X 0 + C (b : ℚ) * X 1, C (c : ℚ) * X 0 + C (e : ℚ) * X 1]

private def mulSubMul (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![(C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (e : ℚ) * X 0 - C (b : ℚ) * X 1),
    (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (a : ℚ) * X 1 - C (c : ℚ) * X 0)]

private theorem aevalMul_eq_aeval_mulZero (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    aevalMulZero a b c e F = aeval (mulZeroAddMulOne a b c e) F := rfl

private theorem eval_aeval_eq_eval (g : Fin 2 → ℤ) (h : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (P : MvPolynomial (Fin 2) ℤ) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem evalDef_aevalMul_eq_evalDef (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    evalDefMvPolynomial (aevalMulZero a b c e F) x y = evalDefMvPolynomial F (a * x + b * y) (c * x + e * y) := by
  unfold evalDefMvPolynomial
  have fn94 : (fun l => eval ![x, y] (mulZeroAddMulOne a b c e l)) = ![a * x + b * y, c * x + e * y] := by
    funext i
    fin_cases i <;> simp [mulZeroAddMulOne]
  rw [aevalMul_eq_aeval_mulZero, eval_aeval_eq_eval, fn94]

private theorem squarefree4 {R G : Type*} [CommRing R] [FunLike G R R] [RingHomClass G
    R R]
    (f g : G) (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p) {P : R} (hP : Squarefree P) :
    Squarefree (f P) := by
  unfold Squarefree at hP ⊢
  intro y hy
  have h1 : g y * g y ∣ P := by
    obtain ⟨z, hz⟩ := hy
    exact ⟨g z, by rw [← map_mul, ← map_mul, ← hz, hgf]⟩
  have h2 := (hP _ h1).map f
  rwa [hfg] at h2

private theorem map_castRingHom_aevalMul_eq (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom ℚ) (aevalMulZero a b c e F) = aeval (mulZeroAdd a b c e) (map (Int.castRingHom ℚ)
        F) := by
  have hvw : ∀ i, map (Int.castRingHom ℚ) (mulZeroAddMulOne a b c e i) = mulZeroAdd a b c e i := by
    intro i
    fin_cases i <;> simp [mulZeroAddMulOne, mulZeroAdd]
  rw [aevalMul_eq_aeval_mulZero]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, map_X, hp, hvw]

theorem isHomogeneous_aevalMul {d : ℕ} {a b c e : ℤ} {F : MvPolynomial (Fin 2) ℤ}
    (h6 : a * e - b * c = 1 ∨ a * e - b * c = -1) (hF : IsHomogeneousAndSquarefree d F) : IsHomogeneousAndSquarefree d (aevalMulZero a
        b c e F) := by
  refine ⟨?_, ?_⟩
  · have fn94 : ∀ i, (mulZeroAddMulOne a b c e i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X e 1)
    have h := hF.1.eval₂ (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) (mulZeroAddMulOne a b c e)
      (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ _) fn94
    rw [one_mul] at h
    rw [aevalMul_eq_aeval_mulZero, aeval_def]
    exact h
  · have hz : (a * e - b * c) ^ 2 = 1 := by
      rcases h6 with h | h <;> rw [h] <;> norm_num
    have hq : ((a : ℚ) * e - b * c) ^ 2 = 1 := by exact_mod_cast hz
    have hD : (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ) : MvPolynomial (Fin 2) ℚ) ^ 2 = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, hq, map_one]
    have e1 : ∀ p, aeval (mulZeroAdd a b c e) (aeval (mulSubMul a b c e) p) = p := by
      have h : (aeval (mulZeroAdd a b c e)).comp (aeval (mulSubMul a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (mulZeroAdd a b c e) (aeval (mulSubMul a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [mulZeroAdd, mulSubMul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (mulZeroAdd a b c e) (aeval (mulSubMul a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [mulZeroAdd, mulSubMul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    have e2 : ∀ p, aeval (mulSubMul a b c e) (aeval (mulZeroAdd a b c e) p) = p := by
      have h : (aeval (mulSubMul a b c e)).comp (aeval (mulZeroAdd a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (mulSubMul a b c e) (aeval (mulZeroAdd a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [mulZeroAdd, mulSubMul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (mulSubMul a b c e) (aeval (mulZeroAdd a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [mulZeroAdd, mulSubMul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    rw [map_castRingHom_aevalMul_eq]
    exact squarefree4 (aeval (mulZeroAdd a b c e)) (aeval (mulSubMul a b c e))
      e1 e2 hF.2

private theorem zero_le16 (p : MvPolynomial (Fin 2) ℤ) : 0 ≤ fn205 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem eq_sum_mem_abs {p : MvPolynomial (Fin 2) ℤ} {S : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ S) : fn205 p = ∑ m ∈ S, |(p.coeff m : ℝ)| := by
  unfold fn205
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem add_le_add10 (p q : MvPolynomial (Fin 2) ℤ) : fn205 (p + q) ≤ fn205 p + fn205 q := by
  rw [eq_sum_mem_abs (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    eq_sum_mem_abs (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    eq_sum_mem_abs (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem sum_mem_le_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    fn205 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, fn205 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fn205]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add10 _ _).trans (add_le_add le_rfl ih)

private theorem monomial_le_abs (s : Fin 2 →₀ ℕ) (c : ℤ) : fn205 (monomial s c) ≤ |(c : ℝ)| := by
  rw [eq_sum_mem_abs MvPolynomial.support_monomial_subset]
  simp

private theorem mul_le_mul5 (p q : MvPolynomial (Fin 2) ℤ) : fn205 (p * q) ≤ fn205 p * fn205 q := by
  have hpq : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) :=
      by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hpq]
  calc fn205 (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, fn205 (monomial (i + j) (p.coeff i * q.coeff j)) :=
        (sum_mem_le_sum _ _).trans (Finset.sum_le_sum fun i _ => sum_mem_le_sum _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, |(p.coeff i : ℝ)| * |(q.coeff j : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (monomial_le_abs _ _).trans (le_of_eq ?_)
        rw [Int.cast_mul, abs_mul]
    _ = fn205 p * fn205 q := by simp only [fn205, Finset.sum_mul_sum]

private theorem one_mvPolynomial_fin_le : fn205 (1 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
  have h : (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 := by rw [← C_1, C_apply]
  rw [h]
  exact (monomial_le_abs _ _).trans (by simp)

private theorem pow_le_pow7 (p : MvPolynomial (Fin 2) ℤ) (k : ℕ) : fn205 (p ^ k) ≤ fn205 p ^ k := by
  induction k with
  | zero => simpa using one_mvPolynomial_fin_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul5 _ _).trans (mul_le_mul_of_nonneg_right ih (zero_le16 _))

private theorem prod_mem_le_prod2 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    fn205 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, fn205 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mvPolynomial_fin_le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mul_le_mul5 _ _).trans (mul_le_mul_of_nonneg_left ih (zero_le16 _))

private theorem mul_le_abs_mul (c : ℤ) (p : MvPolynomial (Fin 2) ℤ) : fn205 (C c * p) ≤ |(c : ℝ)| * fn205 p
    :=
  (mul_le_mul5 _ _).trans (mul_le_mul_of_nonneg_right (by rw [C_apply]; exact monomial_le_abs _ _)
      (zero_le16 _))

private theorem mul_zero_add_mul (a b : ℤ) :
    fn205 (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℤ) ≤ |(a : ℝ)| + |(b : ℝ)| := by
  refine (add_le_add10 _ _).trans (add_le_add ?_ ?_) <;>
  · rw [C_mul_X_eq_monomial]
    exact monomial_le_abs _ _

theorem aevalMul_le_max_abs {d : ℕ} (a b c e : ℤ) {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    fn205 (aevalMulZero a b c e F) ≤ ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) ^ d * fn205 F := by
  set M : ℝ := ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) with hM
  have fn94 : ∀ i, fn205 (mulZeroAddMulOne a b c e i) ≤ M := by
    intro i
    fin_cases i
    · refine (mul_zero_add_mul a b).trans ?_
      rw [hM]
      push_cast
      exact le_max_left _ _
    · refine (mul_zero_add_mul c e).trans ?_
      rw [hM]
      push_cast
      exact le_max_right _ _
  have hsum : aevalMulZero a b c e F =
      ∑ m ∈ F.support, aeval (mulZeroAddMulOne a b c e) (monomial m (F.coeff m)) := by
    rw [aevalMul_eq_aeval_mulZero]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (sum_mem_le_sum _ _).trans ?_
  rw [fn205, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have h6 : ∑ i ∈ m.support, m i = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp hm)
    have h2 : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    exact h2
  have h8 : fn205 (m.prod fun i k => mulZeroAddMulOne a b c e i ^ k) ≤ M ^ d := by
    rw [Finsupp.prod]
    refine (prod_mem_le_prod2 _ _).trans ?_
    refine (Finset.prod_le_prod₀ (fun i _ => zero_le16 _)
      (fun i _ => (pow_le_pow7 _ _).trans (pow_le_pow_left₀ (zero_le16 _) (fn94 i) _))).trans (le_of_eq
          ?_)
    rw [Finset.prod_pow_eq_pow_sum, h6]
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (mul_le_abs_mul _ _).trans ?_
  rw [mul_comm (M ^ d)]
  exact mul_le_mul_of_nonneg_left h8 (abs_nonneg _)

end ExplicitBounds2.RothTheorem2
