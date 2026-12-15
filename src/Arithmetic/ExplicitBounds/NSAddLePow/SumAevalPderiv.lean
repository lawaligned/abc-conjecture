import Arithmetic.ExplicitBounds.SumMemMvPolynomialEqNatAbs
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow.NSAevalEqGt2
open MvPolynomial

section Sec34
variable {τ : Type} [Fintype τ]

def sumAevalPderiv (x v : τ → ℚ) (P : MvPolynomial τ ℤ) : ℚ := ∑ l, aeval x (pderiv l P) * v l

variable (x v : τ → ℚ)

theorem sumAeval_add_eq_sumAeval (P Q : MvPolynomial τ ℤ) :
    sumAevalPderiv x v (P + Q) = sumAevalPderiv x v P + sumAevalPderiv x v Q := by
  simp [sumAevalPderiv, add_mul, Finset.sum_add_distrib]

theorem sumAeval_sub_eq_sumAeval (P Q : MvPolynomial τ ℤ) :
    sumAevalPderiv x v (P - Q) = sumAevalPderiv x v P - sumAevalPderiv x v Q := by
  simp [sumAevalPderiv, sub_mul, Finset.sum_sub_distrib]

theorem sumAeval_eq_zero (z : ℤ) : sumAevalPderiv x v (C z) = 0 := by simp [sumAevalPderiv]

theorem sumAeval_eq [DecidableEq τ] (u : τ) : sumAevalPderiv x v (X u) = v u := by
  simp [sumAevalPderiv, pderiv_X, Pi.single_apply]

theorem sumAeval_mul_eq_aeval (P Q : MvPolynomial τ ℤ) :
    sumAevalPderiv x v (P * Q) = aeval x P * sumAevalPderiv x v Q + aeval x Q * sumAevalPderiv x v P := by
  simp only [sumAevalPderiv, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem sumAeval_mul_eq_mul (z : ℤ) (P : MvPolynomial τ ℤ) : sumAevalPderiv x v (C z * P) =
    z * sumAevalPderiv x v P := by
  rw [sumAeval_mul_eq_aeval, sumAeval_eq_zero]
  simp

theorem sumAeval_pow_eq_mul (P : MvPolynomial τ ℤ) (n : ℕ) :
    sumAevalPderiv x v (P ^ n) = n * aeval x P ^ (n - 1) * sumAevalPderiv x v P := by
  simp only [sumAevalPderiv, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast,
    map_pow, Finset.mul_sum, mul_assoc]

theorem sumAeval_sum_mem_eq {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    sumAevalPderiv x v (∑ i ∈ t, f i) = ∑ i ∈ t, sumAevalPderiv x v (f i) := by
  simp only [sumAevalPderiv, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem sumAeval_eq_gt_eq [DecidableEq τ] (j : τ) (P : MvPolynomial τ ℤ) :
    sumAevalPderiv x (fun l => if l = j then 1 else 0) P = aeval x (pderiv j P) := by
  simp [sumAevalPderiv]

omit [Fintype τ] in
theorem pderiv_aeval_eq_sum {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval φ p) = ∑ l,
        aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

omit [Fintype τ] in
theorem aeval_subst_eq {σ : Type} (φ : σ → MvPolynomial τ ℤ) (p : MvPolynomial σ ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem sumAeval_aeval_eq_sum {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) :
    sumAevalPderiv x v (aeval φ p) = ∑ l, aeval (fun m => aeval x (φ m)) (pderiv l p) * sumAevalPderiv x v
        (φ l) := by
  simp only [sumAevalPderiv, pderiv_aeval_eq_sum, map_sum, map_mul, aeval_subst_eq, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end Sec34

def fn14 {σ : Type} (q : ℤ) (c : ℕ) (P : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ P.support, monomial m (P.coeff m * q ^ (c - m.sum fun _ e => e))

theorem aeval_eq_gt_algebraMap {σ R : Type} [CommRing R] [Algebra ℤ R] (q : ℤ) {c : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.totalDegree ≤ c) (z : σ → R) :
    aeval (fun l => algebraMap ℤ R q * z l) (fn14 q c P) = algebraMap ℤ R q ^ c * aeval z P := by
  conv_rhs => rw [P.as_sum]
  simp only [fn14, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (le_totalDegree hm).trans hP
  have h6 : (m.prod fun l e => (algebraMap ℤ R q * z l) ^ e) =
      algebraMap ℤ R q ^ (m.sum fun _ e => e) * m.prod fun l e => z l ^ e := by
    simp only [mul_pow, Finsupp.prod_mul]
    congr 1
    simp [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  have hc : algebraMap ℤ R q ^ c =
      algebraMap ℤ R q ^ (c - m.sum fun _ e => e) * algebraMap ℤ R q ^ (m.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hm']
  rw [h6, hc, map_mul, map_pow]
  ring

theorem sum_aeval_eq_gt {d : ℕ} (q : ℤ) {c : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ c)
    (a t : Fin d → ℚ) :
    ∑ l, aeval (fun m => (q : ℚ) * a m) (pderiv l (fn14 q c P)) * ((q : ℚ) * t l) =
      (q : ℚ) ^ c * ∑ l, aeval a (pderiv l P) * t l := by
  have h := congrArg (sumAevalPderiv a t) (aeval_eq_gt_algebraMap q hP (X : Fin d → MvPolynomial (Fin d) ℤ))
  have e : ∀ m, sumAevalPderiv a t (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * t m := by
    intro m
    rw [MvPolynomial.algebraMap_eq, sumAeval_mul_eq_mul, sumAeval_eq]
  have fieldMulEqProdFinPow : ∀ m, aeval a (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * a m := by
    intro m
    simp [MvPolynomial.algebraMap_eq]
  rw [sumAeval_aeval_eq_sum] at h
  simp only [e, fieldMulEqProdFinPow] at h
  rw [MvPolynomial.algebraMap_eq, ← map_pow, sumAeval_mul_eq_mul, aeval_X_left_apply] at h
  simpa [sumAevalPderiv] using h

theorem sumMem_mvPolynomial_eq_natAbs3 {σ : Type} (z : ℤ) : ExplicitBounds2.sumMemSupportCoeffNatAbs (C z : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_apply, ExplicitBounds2.sumMem_monomial_eq_natAbs]

theorem sumMem_mvPolynomial_eq_one2 {σ : Type} (u : σ) : ExplicitBounds2.sumMemSupportCoeffNatAbs (X u : MvPolynomial σ ℤ) = 1 :=
  (ExplicitBounds2.sumMem_monomial_eq_natAbs (Finsupp.single u 1) 1).trans Int.natAbs_one

theorem sumMem_mul_mvPolynomial_eq {σ : Type} (z : ℤ) (u : σ) : ExplicitBounds2.sumMemSupportCoeffNatAbs (C z * X u : MvPolynomial σ ℤ) =
    z.natAbs := by
  rw [C_mul_X_eq_monomial, ExplicitBounds2.sumMem_monomial_eq_natAbs]

theorem mul_mvPolynomial_totalDegree_le_one {σ : Type} (z : ℤ) (u : σ) :
    (C z * X u : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem sumMem_sub_le_sumMem3 {σ : Type} (P Q : MvPolynomial σ ℤ) : ExplicitBounds2.sumMemSupportCoeffNatAbs (P - Q) ≤
    ExplicitBounds2.sumMemSupportCoeffNatAbs P + ExplicitBounds2.sumMemSupportCoeffNatAbs Q := by
  rw [sub_eq_add_neg]
  exact (ExplicitBounds2.sumMem_add_le_sumMem_add_sumMem2 _ _).trans (by rw [ExplicitBounds2.sumMem_sub_eq_sumMem4])

theorem sumMem_sum_mem_le {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, ExplicitBounds2.sumMemSupportCoeffNatAbs (f i) ≤ B) : ExplicitBounds2.sumMemSupportCoeffNatAbs (∑ i ∈ t, f i) ≤ t.card * B :=
  (ExplicitBounds2.sumMem_sum_mem_le_sum_mem_sumMem2 _ _).trans (by simpa using Finset.sum_le_card_nsmul t _ B h)

theorem sum_mem_totalDegree_le {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, (f i).totalDegree ≤ B) : (∑ i ∈ t, f i).totalDegree ≤ B :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem sumMem_rename_eq_sumMem {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ExplicitBounds2.sumMemSupportCoeffNatAbs (rename f P) = ExplicitBounds2.sumMemSupportCoeffNatAbs P := by
  classical
  unfold ExplicitBounds2.sumMemSupportCoeffNatAbs
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

end ExplicitBounds2.NS393.NSAddLePow.NSAevalEqGt2
