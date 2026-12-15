import Arithmetic.Roth.MulLogAdd

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2 MvPolynomial

def sumMemSupport7 (F : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)

theorem sumMem_eval_eq_evalDef (F : MvPolynomial (Fin 2) ℤ) (t : ℤ) :
    (sumMemSupport7 F).eval t = evalDefMvPolynomial F t 1 := by
  unfold sumMemSupport7 evalDefMvPolynomial
  rw [MvPolynomial.eval_eq', Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem zero_add_one_eq {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem sumMem_natDegree_le2 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    (sumMemSupport7 F).natDegree ≤ d := by
  unfold sumMemSupport7
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := zero_add_one_eq hF hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem sumMem_coeff_zero_eq {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : (sumMemSupport7 F).coeff (m 0) = F.coeff m := by
  unfold sumMemSupport7
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single m]
  · simp
  · intro m' hm' x2
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply x2
      have h1 := zero_add_one_eq hF hm
      have h2 := zero_add_one_eq hF hm'
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.mk_one, Fin.isValue]
        omega
    · rfl
  · intro h
    exact absurd hm h

theorem sumMem_ne_zero2 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (h0 : F ≠ 0) : sumMemSupport7 F ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm' : m ∈ F.support := mem_support_iff.mpr hm
  intro hp
  have := sumMem_coeff_zero_eq hF hm'
  rw [hp, Polynomial.coeff_zero] at this
  exact hm this.symm

theorem one_le_and_le_add_one_and {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : IsHomogeneousAndSquarefree d F) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d + 1 ∧ evalDefMvPolynomial F (-(j : ℤ)) 1 ≠ 0 := by
  have h0 : F ≠ 0 := by
    rintro rfl
    have h2 := hF.2
    rw [map_zero] at h2
    exact not_squarefree_zero h2
  by_contra h6
  push_neg at h6
  apply sumMem_ne_zero2 hF.1 h0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (sumMemSupport7 F)
    (f := fun i : Fin (d + 1) => -((i : ℕ) + 1 : ℤ)) ?_ ?_ ?_
  · intro a b hab
    simp only [neg_inj] at hab
    exact Fin.ext (by exact_mod_cast (add_right_cancel hab))
  · intro i
    rw [sumMem_eval_eq_evalDef]
    have := h6 ((i : ℕ) + 1) (by omega) (by omega)
    simpa using this
  · simpa using Nat.lt_succ_of_le (sumMem_natDegree_le2 hF.1)

end ExplicitBounds2.RothTheorem2
