module
public import Support.NSAux.LeCoeffMemMulPow

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace NSAux32
namespace NSCoeffMemVariable
open MvPolynomial
open scoped Polynomial

section Theta
variable {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ]

def fn109 (v : σ) : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] :=
  aeval fun u => if u = v then Polynomial.X else Polynomial.C (X u)

theorem eq293 (v : σ) : fn109 (k := k) v (X v) = Polynomial.X := by simp [fn109]

theorem eval_eq2 (v : σ) (f : MvPolynomial σ k) : (fn109 v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [fn109, Polynomial.algebraMap_apply]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f u hf =>
    rw [map_mul, Polynomial.eval_mul, hf]
    simp only [fn109, aeval_X]
    split_ifs with h <;> simp [h]

theorem eq210 {v : σ} {s : Set σ} (fn94 : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : fn109 v g = Polynomial.C g := by
  rw [supported_eq_adjoin_X] at hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    have : u ≠ v := fun h => fn94 (h ▸ hu)
    simp [fn109, this]
  | algebraMap r => simp [fn109, Polynomial.algebraMap_apply]
  | add x y _ _ hx hy => rw [map_add, hx, hy, Polynomial.C_add]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, Polynomial.C_mul]

def CoeffMemVariable (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem CoeffMemVariable.add (hP : CoeffMemVariable S P) (hQ : CoeffMemVariable S Q) : CoeffMemVariable S (P + Q) := fun r => by
  rw [Polynomial.coeff_add]; exact S.add_mem (hP r) (hQ r)

theorem CoeffMemVariable.aux36 (hP : CoeffMemVariable S P) (hQ : CoeffMemVariable S Q) : CoeffMemVariable S (P - Q) := fun r => by
  rw [Polynomial.coeff_sub]; exact S.sub_mem (hP r) (hQ r)

theorem CoeffMemVariable.mul (hP : CoeffMemVariable S P) (hQ : CoeffMemVariable S Q) : CoeffMemVariable S (P * Q) := fun r => by
  rw [Polynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _)

theorem CoeffMemVariable.C {a : MvPolynomial σ k} (ha : a ∈ S) : CoeffMemVariable S (Polynomial.C a) := fun r => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

theorem CoeffMemVariable.pow6 (m : ℕ) : CoeffMemVariable S (Polynomial.X ^ m) := fun r => by
  rw [Polynomial.coeff_X_pow]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem CoeffMemVariable.X : CoeffMemVariable S Polynomial.X := by
  simpa using CoeffMemVariable.pow6 (S := S) 1

theorem CoeffMemVariable.derivative2 (hP : CoeffMemVariable S P) : CoeffMemVariable S (Polynomial.derivative P) := fun r => by
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (S.natCast_mem r) S.one_mem)

theorem coeffMem_supported {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    CoeffMemVariable (supported k (s \ {v})) (fn109 v f) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases h : u = v
    · simp only [fn109, aeval_X, h, if_true]; exact CoeffMemVariable.X
    · simp only [fn109, aeval_X, h, if_false]
      exact CoeffMemVariable.C (X_mem_supported.mpr ⟨hu, h⟩)
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply]
    exact CoeffMemVariable.C (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

theorem eval_eq4 {v : σ} {s : Set σ} (fn94 : v ∉ s) (hP : CoeffMemVariable (supported k s) P) :
    fn109 v (P.eval (X v)) = P := by
  calc fn109 v (P.eval (X v))
      = fn109 v (∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * X v ^ r) := by
        rw [Polynomial.eval_eq_sum_range]
    _ = ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r := by
        simp only [map_sum, map_mul, map_pow, eq210 fn94 (hP _), eq293]
    _ = P := P.as_sum_range_C_mul_X_pow.symm

theorem eq_zero47 {v : σ} {s : Set σ} (fn94 : v ∉ s) (hP : CoeffMemVariable (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← eval_eq4 fn94 hP, h, map_zero]

end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def sumMemRangeNatDegreeAdd (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem sumMem_coeff_eq_coeff (δ : Derivation k A A) (P : A[X]) (r : ℕ) : (sumMemRangeNatDegreeAdd δ P).coeff r = δ (P.coeff r) := by
  classical
  simp only [sumMemRangeNatDegreeAdd, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]

theorem eval_eq_sumMem_eval (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (sumMemRangeNatDegreeAdd δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have hd : Polynomial.derivative P = ∑ r ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff r * r) * Polynomial.X ^ (r - 1) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, Polynomial.derivative_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, hd, sumMemRangeNatDegreeAdd]
  simp only [map_sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end Dc

end NSCoeffMemVariable
end NSAux32
