import Arithmetic.ExplicitBounds.CurveHeights.Value

noncomputable section
namespace ExplicitBounds2.CurveHeights2.NSAevalOneEval
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

private def GroupRing (n : ℕ) (P : (mvPolynomialFinSection F)[X]) : Prop :=
  P.natDegree ≤ n ∧ ∀ i ≤ n, (P.coeff i).IsHomogeneous (n - i)

private theorem zero10 (n : ℕ) : GroupRing n (0 : (mvPolynomialFinSection F)[X]) :=
  ⟨by simp, fun i _ => by rw [coeff_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _⟩

private theorem add_add2 {n : ℕ} {P Q : (mvPolynomialFinSection F)[X]} (hP : GroupRing n P) (hQ : GroupRing n Q) : GroupRing n (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i hi => by
    rw [coeff_add]; exact (hP.2 i hi).add (hQ.2 i hi)⟩

private theorem groupRing_mul {n : ℕ} {P : (mvPolynomialFinSection F)[X]} (c : mvPolynomialFinSection F) (hc : c.IsHomogeneous 0) (hP : GroupRing n P) :
    GroupRing n (Polynomial.C c * P) :=
  ⟨(natDegree_C_mul_le _ _).trans hP.1, fun i hi => by
    rw [coeff_C_mul]
    have h := hc.mul (hP.2 i hi)
    rwa [zero_add] at h⟩

private theorem mul_add2 {m n : ℕ} {P Q : (mvPolynomialFinSection F)[X]} (hP : GroupRing m P) (hQ : GroupRing n Q) :
    GroupRing (m + n) (P * Q) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i _ => ?_⟩
  rw [coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 ≤ m
  · by_cases h2 : x.2 ≤ n
    · have h := (hP.2 _ h1).mul (hQ.2 _ h2)
      rwa [show m - x.1 + (n - x.2) = m + n - i by omega] at h
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt (not_le.mp h2)), mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_eq_zero_of_natDegree_lt (hP.1.trans_lt (not_le.mp h1)), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem groupRing_zero_one_mvPolynomial : GroupRing 0 (1 : (mvPolynomialFinSection F)[X]) :=
  ⟨by simp, fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [coeff_one_zero]
    exact MvPolynomial.isHomogeneous_one _ _⟩

private theorem groupRing_mul_pow {n : ℕ} {P : (mvPolynomialFinSection F)[X]} (hP : GroupRing n P) (k : ℕ) : GroupRing (k * n) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact groupRing_zero_one_mvPolynomial
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mul_add2 ih hP

private theorem groupRing_one_mvPolynomial : GroupRing 1 (Polynomial.X : (mvPolynomialFinSection F)[X]) := by
  refine ⟨natDegree_X_le, fun i hi => ?_⟩
  interval_cases i
  · rw [coeff_X_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_X_one]; exact MvPolynomial.isHomogeneous_one _ _

private theorem groupRing_one_add_mul (A c : mvPolynomialFinSection F) (hA : A.IsHomogeneous 1) (hc : c.IsHomogeneous 0) :
    GroupRing 1 (Polynomial.C A + Polynomial.C c * Polynomial.X) := by
  refine ⟨by rw [add_comm]; exact natDegree_linear_le, fun i hi => ?_⟩
  interval_cases i
  · simpa using hA
  · simpa using hc

private theorem groupRing_one_zero_add (u : F) : GroupRing 1
    (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) :=
  groupRing_one_add_mul _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem groupRing_one_add_mul2 (v : F) : GroupRing 1 (Polynomial.C (MvPolynomial.X 1) + Polynomial.C
    (MvPolynomial.C v) * Polynomial.X) :=
  groupRing_one_add_mul _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem monomial_eq_mul_zero (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    fn282 u v (MvPolynomial.monomial s c) = Polynomial.C (MvPolynomial.C c) *
      (((Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) ^ s
          0 * Polynomial.X ^ s 1) *
        (Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X) ^ s
            2) := by
  rw [fn282, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem groupRing_zero_add_one (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    GroupRing (s 0 + s 1 + s 2) (fn282 u v (MvPolynomial.monomial s c)) := by
  rw [monomial_eq_mul_zero]
  refine groupRing_mul _ (MvPolynomial.isHomogeneous_C _ _) ?_
  have h := mul_add2 (mul_add2 (groupRing_mul_pow (groupRing_one_zero_add u) (s 0)) (groupRing_mul_pow groupRing_one_mvPolynomial (s 1)))
    (groupRing_mul_pow (groupRing_one_add_mul2 v) (s 2))
  simpa only [mul_one] using h

private theorem monomial_coeff_zero_add (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    (fn282 u v (MvPolynomial.monomial s c)).coeff (s 0 + s 1 + s 2) =
      MvPolynomial.C (MvPolynomial.eval ![u, 1, v] (MvPolynomial.monomial s c)) := by
  have h0 := (groupRing_mul_pow (groupRing_one_zero_add u) (s 0)).1
  have h1 := (groupRing_mul_pow (groupRing_one_mvPolynomial (F := F)) (s 1)).1
  have h2 := (groupRing_mul_pow (groupRing_one_add_mul2 v) (s 2)).1
  have p0 := coeff_pow_of_natDegree_le (m := s 0) (groupRing_one_zero_add u).1
  have p2 := coeff_pow_of_natDegree_le (m := s 2) (groupRing_one_add_mul2 v).1
  rw [mul_one] at h0 h1 h2 p0 p2
  rw [monomial_eq_mul_zero, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le
      (natDegree_mul_le.trans (add_le_add h0 h1)) h2,
    coeff_mul_add_eq_of_natDegree_le h0 h1, p0, p2, coeff_X_pow_self, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, ite_false, zero_add,
      mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow,
    map_mul, map_pow]

theorem covec_one {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) : Covec 1 N (one3 G u v) := by
  classical
  have hsum : fn282 u v G = ∑ s ∈ G.support, fn282 u v (MvPolynomial.monomial s (G.coeff s)) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  have h6 : ∀ s ∈ G.support, s 0 + s 1 + s 2 = N := fun s hs => by
    have h := hH (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hW : GroupRing N (fn282 u v G) := by
    rw [hsum]
    refine Finset.sum_induction _ (GroupRing N) (fun _ _ => add_add2) (zero10 N) fun s hs => ?_
    rw [← h6 s hs]
    exact groupRing_zero_add_one u v s _
  have hlead : (fn282 u v G).coeff N = MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G) := by
    rw [hsum, finsetSum_coeff]
    conv_rhs => rw [G.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← h6 s hs, monomial_coeff_zero_add]
  have hM : GroupRing N (one3 G u v) := groupRing_mul _ (MvPolynomial.isHomogeneous_C _ _) hW
  have h8 : (one3 G u v).coeff N = 1 := by
    rw [one3, coeff_C_mul, hlead, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have h9 : (one3 G u v).natDegree = N :=
    natDegree_eq_of_le_of_coeff_ne_zero hM.1 (by rw [h8]; exact one_ne_zero)
  refine ⟨?_, h9, fun i hi => ?_⟩
  · show (one3 G u v).leadingCoeff = 1
    rw [leadingCoeff, h9, h8]
  · rw [one_mul]
    exact hM.2 i hi

end ExplicitBounds2.CurveHeights2.NSAevalOneEval
