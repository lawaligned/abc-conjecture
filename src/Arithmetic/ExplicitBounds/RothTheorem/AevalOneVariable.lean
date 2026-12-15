import Arithmetic.ExplicitBounds.RothTheorem.DefMapAlgebraFact

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open MvPolynomial

def aevalOneVariable (R : Type) [CommRing R] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.X, 1]

variable {R : Type} [CommRing R]

theorem aevalOne_homogenize_eq {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (aevalOneVariable R F).homogenize d = F :=
  Polynomial.homogenize_eq_of_isHomogeneous hF rfl

theorem zero_add_one_eq2 {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h

theorem aevalOne_coeff_eq_sum (F : MvPolynomial (Fin 2) R) (k : ℕ) :
    (aevalOneVariable R F).coeff k = ∑ m ∈ F.support, if m 0 = k then F.coeff m else 0 := by
  rw [aevalOneVariable, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne (m 0) k with h | h
  · subst h
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  · simp [Fin.prod_univ_two, Polynomial.algebraMap_eq, h, h.symm]

theorem aevalOne_coeff_eq_coeff_single_zero_add {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d)
    {k : ℕ} (hk : k ≤ d) :
    (aevalOneVariable R F).coeff k = F.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) := by
  have h := Polynomial.coeff_homogenize (aevalOneVariable R F) d
    (Finsupp.single 0 k + Finsupp.single 1 (d - k))
  rw [aevalOne_homogenize_eq hF] at h
  rw [h]
  simp [Nat.add_sub_cancel' hk]

theorem aevalOne_natDegree_le {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (aevalOneVariable R F).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [aevalOne_coeff_eq_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := zero_add_one_eq2 hF hm
  rw [ite_eq_right_iff]
  intro
  omega

theorem eq184 {F G : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous d) (h : aevalOneVariable R F = aevalOneVariable R G) : F = G := by
  rw [← aevalOne_homogenize_eq hF, ← aevalOne_homogenize_eq hG, h]

theorem eval_one_zero_eq {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    eval ![1, 0] F = F.coeff (Finsupp.single 0 d) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm x2
    have h := zero_add_one_eq2 hF hm
    have h1 : m 1 ≠ 0 := by
      intro h1
      apply x2
      ext i
      fin_cases i <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h1]
  · intro hm
    simp [notMem_support_iff.mp hm]

theorem aevalOne_map_eq_aevalOne {S : Type} [CommRing S] (φ : R →+* S) (F : MvPolynomial (Fin 2) R) :
    aevalOneVariable S (MvPolynomial.map φ F) = (aevalOneVariable R F).map φ := by
  have h : (aevalOneVariable S).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom φ).comp (aevalOneVariable R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [aevalOneVariable]
    · intro i
      fin_cases i <;> simp [aevalOneVariable]
  exact RingHom.congr_fun h F

theorem squarefree_aevalOne {K : Type} [Field K] {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hsq : Squarefree F) : Squarefree (aevalOneVariable K F) := by
  have hF' := aevalOne_homogenize_eq hF
  have h6 : aevalOneVariable K F ≠ 0 := by
    intro h0
    apply hsq.ne_zero
    rw [← hF', h0, Polynomial.homogenize_zero]
  intro g ⟨h, hgh⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h6 (by simpa using hgh)
  have oneAddListHeight2_2 : h ≠ 0 := by
    rintro rfl
    exact h6 (by simpa using hgh)
  have h8 : g.natDegree + g.natDegree + h.natDegree ≤ d := by
    have := aevalOne_natDegree_le hF
    rwa [hgh, Polynomial.natDegree_mul (mul_ne_zero hg0 hg0) oneAddListHeight2_2,
      Polynomial.natDegree_mul hg0 hg0] at this
  obtain ⟨k, hdk, hk⟩ : ∃ k, d = g.natDegree + g.natDegree + k ∧ h.natDegree ≤ k :=
    ⟨d - (g.natDegree + g.natDegree), by omega, by omega⟩
  have h9 : F = g.homogenize g.natDegree * g.homogenize g.natDegree * h.homogenize k := by
    rw [← hF', hgh, hdk, Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le hk,
      Polynomial.homogenize_mul _ _ le_rfl le_rfl]
  have hu := (hsq _ ⟨_, h9⟩).map (aevalOneVariable K)
  rwa [show aevalOneVariable K (g.homogenize g.natDegree) = g from
    Polynomial.aeval_homogenize_X_one g le_rfl] at hu

end ExplicitBounds2.RothTheorem2
