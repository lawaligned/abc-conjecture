import Mathlib

noncomputable section
namespace ExplicitBounds2
open MvPolynomial

variable {K : Type} [Field K]

theorem weight_one_eq_zero_add_one (d : Fin 2 →₀ ℕ) : Finsupp.weight 1 d = d 0 + d 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem eq_single_one {d : Fin 2 →₀ ℕ} {k : ℕ} (h0 : d 0 = 0)
    (hk : d 0 + d 1 = k) : d = Finsupp.single 1 k := by
  ext i
  fin_cases i <;> simp_all

theorem mul_isHomogeneous {φ : MvPolynomial (Fin 2) K} {m : ℕ} (hφ : φ.IsHomogeneous m)
    (c : K) :
    (C c * φ).IsHomogeneous m :=
  hφ.C_mul c

theorem eval_zero_one_eq {P : MvPolynomial (Fin 2) K} {k : ℕ}
    (hP : P.IsHomogeneous k) :
    eval ![0, 1] P = P.coeff (Finsupp.single 1 k) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 1 k)]
  · simp [Finsupp.single_apply]
  · intro b hb x2
    have hw := hP (mem_support_iff.1 hb)
    rw [weight_one_eq_zero_add_one] at hw
    have h0 : b 0 ≠ 0 := fun h0 => x2 (eq_single_one h0 hw)
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.1 h]

private theorem eq_zero_mul {R : MvPolynomial (Fin 2) K} (h : ∀ d ∈ R.support, 1 ≤ d 0) :
    ∃ Q, R = X 0 * Q := by
  refine ⟨∑ d ∈ R.support, monomial (d - Finsupp.single 0 1) (R.coeff d), ?_⟩
  rw [Finset.mul_sum]
  refine R.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
  rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (h d hd))]

private theorem isHomogeneous_sub_one {Q : MvPolynomial (Fin 2) K} {k : ℕ}
    (h : (X 0 * Q).IsHomogeneous k) : Q.IsHomogeneous (k - 1) := by
  intro d hd
  have hc : (X 0 * Q).coeff (Finsupp.single 0 1 + d) ≠ 0 := by rwa [coeff_X_mul]
  have hw := h hc
  rw [weight_one_eq_zero_add_one] at hw ⊢
  simp at hw
  omega

private theorem eq_zero30 {Q : MvPolynomial (Fin 2) K}
    (h : (X 0 * Q).IsHomogeneous 0) : Q = 0 := by
  ext d
  by_contra hd
  have hc : (X 0 * Q).coeff (Finsupp.single 0 1 + d) ≠ 0 := by simpa [coeff_X_mul] using hd
  have hw := h hc
  rw [weight_one_eq_zero_add_one] at hw
  simp at hw

private theorem isHomogeneous_sub_one_and_eq_zero_imp {P : MvPolynomial (Fin 2) K} {k : ℕ}
    (hP : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial (Fin 2) K, Q.IsHomogeneous (k - 1) ∧ (k = 0 → Q = 0) ∧
      P = C (P.coeff (Finsupp.single 1 k)) * X 1 ^ k + X 0 * Q := by
  have hR := hP.sub ((isHomogeneous_X_pow (1 : Fin 2) k).C_mul (P.coeff (Finsupp.single 1 k)))
  obtain ⟨Q, hQ⟩ := eq_zero_mul fun d hd => by
    by_contra h0
    have hw := hR (mem_support_iff.1 hd)
    rw [weight_one_eq_zero_add_one] at hw
    obtain rfl := eq_single_one (by omega) hw
    exact (mem_support_iff.1 hd) (by simp [coeff_X_pow])
  rw [hQ] at hR
  refine ⟨Q, isHomogeneous_sub_one hR, ?_, by rw [← hQ]; ring⟩
  rintro rfl
  exact eq_zero30 hR

theorem eq_mul_pow_add {K : Type} [Field K] {Δ : MvPolynomial (Fin 2) K}
    {δ T n L : ℕ} (hΔ : Δ.IsHomogeneous δ) (h6 : eval ![0, 1] Δ ≠ 0) (hL : T * δ + n ≤ L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous L) :
    ∃ A B : MvPolynomial (Fin 2) K, F = A * Δ ^ T + B * X 0 ^ (n + 1) ∧
      A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1)) := by
  let S : Submodule K (MvPolynomial (Fin 2) K) :=
    (homogeneousSubmodule (Fin 2) K (L - T * δ)).map (LinearMap.mulRight K (Δ ^ T)) ⊔
      (homogeneousSubmodule (Fin 2) K (L - (n + 1))).map (LinearMap.mulRight K (X 0 ^ (n + 1)))
  suffices hS : F ∈ S by
    obtain ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, hAB⟩ := Submodule.mem_sup.1 hS
    exact ⟨A, B, hAB.symm, hA, hB⟩
  have h8 : (Δ ^ T).IsHomogeneous (T * δ) := by simpa [mul_comm] using hΔ.pow T
  obtain ⟨G, hG, h9, hD⟩ := isHomogeneous_sub_one_and_eq_zero_imp h8
  rw [← eval_zero_one_eq h8, map_pow] at hD
  have hc : eval ![0, 1] Δ ^ T ≠ 0 := pow_ne_zero _ h6
  have key (j : ℕ) : ∀ i k, n + 1 ≤ i + j → i + k = L → ∀ H : MvPolynomial (Fin 2) K,
      H.IsHomogeneous k → X 0 ^ i * H ∈ S := by
    induction j with
    | zero =>
      intro i k hi hk H hH
      refine Submodule.mem_sup_right ⟨X 0 ^ (i - (n + 1)) * H, ?_, ?_⟩
      · have := (isHomogeneous_X_pow (0 : Fin 2) (i - (n + 1))).mul hH
        rwa [show i - (n + 1) + k = L - (n + 1) by omega] at this
      · rw [LinearMap.mulRight_apply, mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]
    | succ j ih =>
      intro i k hi hk H hH
      by_cases h10 : n + 1 ≤ i
      · exact ih i k (by omega) hk H hH
      obtain ⟨H', x2, h11, h14⟩ := isHomogeneous_sub_one_and_eq_zero_imp hH
      have h15 : X 0 ^ (i + 1) * H' ∈ S := by
        rcases k with _ | k
        · simp [h11 rfl]
        · exact ih (i + 1) k (by omega) (by omega) H' (by simpa using x2)
      obtain ⟨m, rfl⟩ : ∃ m, k = m + T * δ := ⟨k - T * δ, by omega⟩
      have h16 : X 0 ^ i * X 1 ^ m * Δ ^ T ∈ S := by
        refine Submodule.mem_sup_left ⟨X 0 ^ i * X 1 ^ m, ?_, rfl⟩
        have := (isHomogeneous_X_pow (0 : Fin 2) i).mul (isHomogeneous_X_pow (R := K) 1 m)
        rwa [show i + m = L - T * δ by omega] at this
      have h17 : X 0 ^ (i + 1) * (X 1 ^ m * G) ∈ S := by
        by_cases h18 : T * δ = 0
        · simp [h9 h18]
        · have := (isHomogeneous_X_pow (1 : Fin 2) m).mul hG
          exact ih (i + 1) _ (by omega) (by omega) _ this
      have h19 : X 0 ^ i * X 1 ^ (m + T * δ) = (eval ![0, 1] Δ ^ T)⁻¹ •
          (X 0 ^ i * X 1 ^ m * Δ ^ T - X 0 ^ (i + 1) * (X 1 ^ m * G)) := by
        rw [eq_inv_smul_iff₀ hc, smul_eq_C_mul, hD]
        ring
      have hsplit : X 0 ^ i * H = H.coeff (Finsupp.single 1 (m + T * δ)) •
          (X 0 ^ i * X 1 ^ (m + T * δ)) + X 0 ^ (i + 1) * H' := by
        conv_lhs => rw [h14]
        rw [smul_eq_C_mul]
        ring
      rw [hsplit, h19]
      exact S.add_mem (S.smul_mem _ (S.smul_mem _ (S.sub_mem h16 h17))) h15
  simpa using key (n + 1) 0 L (by omega) (by omega) F hF

end ExplicitBounds2
