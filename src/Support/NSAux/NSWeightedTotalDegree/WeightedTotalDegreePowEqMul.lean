module
public import Support.NSAux.EqCarrierEqAbsMem

@[expose] public section

noncomputable section
namespace NSAux32
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

namespace NSWeightedTotalDegree

theorem weightedTotalDegree_one_mvPolynomial_eq (w : σ → ℕ) : weightedTotalDegree w (1 : MvPolynomial σ k) = 0 :=
  Nat.le_zero.1 ((pred_iff_weightedTotalDegree_le 0 _).1 (by simpa using (Pred19.C (w := w) 0 (1 : k))))

theorem weightedTotalDegree_pow_eq_mul (w : σ → ℕ) {F : MvPolynomial σ k} (hF : F ≠ 0) (a : ℕ) :
    weightedTotalDegree w (F ^ a) = a * weightedTotalDegree w F := by
  induction a with
  | zero =>
    rw [pow_zero, zero_mul, weightedTotalDegree_one_mvPolynomial_eq]
  | succ n ih => rw [pow_succ, weightedTotalDegree_mul_eq_weightedTotalDegree (pow_ne_zero _ hF) hF, ih]; ring

theorem gen (w : σ → ℕ) {s : ℕ} (hs : 0 < s) (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ P = U * P₁ ∧ U ∣ H ^ r ∧
      s * weightedTotalDegree w H ≤ 2 * weightedTotalDegree w U ∧
      ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  induction P using (wellFounded_dvdNotUnit (α := MvPolynomial σ k)).induction with
  | _ P ih =>
  by_cases h6 : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → 2 * a < s
  · exact ⟨1, 1, P, 0, one_ne_zero, (one_mul P).symm, dvd_refl _, by simp only [weightedTotalDegree_one_mvPolynomial_eq]; omega, h6⟩
  push Not at h6
  obtain ⟨F, a, hF, ⟨Q, hQ⟩, ha⟩ := h6
  have h8 : a ≠ 0 := by omega
  have h9 : F ^ a ≠ 0 := pow_ne_zero _ hF.ne_zero
  have h10 : Q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hQ; exact hP hQ
  have hlt : DvdNotUnit Q P :=
    ⟨h10, F ^ a, fun hu => hF.not_isUnit ((isUnit_pow_iff h8).1 hu), by rw [hQ, mul_comm]⟩
  obtain ⟨H', U', P₁, r', h11, hQe, hU', x2, x3⟩ := ih Q hlt h10
  have h14 : U' ≠ 0 := left_ne_zero_of_mul (hQe ▸ h10)
  refine ⟨F * H', F ^ a * U', P₁, a + r', mul_ne_zero hF.ne_zero h11, by rw [hQ, hQe, mul_assoc],
    ?_, ?_, x3⟩
  · rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (hU'.trans (pow_dvd_pow _ (by omega)))
  · rw [weightedTotalDegree_mul_eq_weightedTotalDegree hF.ne_zero h11, weightedTotalDegree_mul_eq_weightedTotalDegree h9 h14, weightedTotalDegree_pow_eq_mul w hF.ne_zero]
    have h1 := Nat.mul_le_mul_right (weightedTotalDegree w F) ha
    nlinarith

end NSWeightedTotalDegree

theorem split (w : σ → ℕ) {P : MvPolynomial σ k} {N s M : ℕ} (hP : P ≠ 0) (hN : Pred19 w N P) (hs : 0 < s)
    (hM : N ≤ M * s) : ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ Pred19 w (2 * M) H ∧ P = U * P₁ ∧
      U ∣ H ^ r ∧ ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  obtain ⟨H, U, P₁, r, hH, hPe, hU, x2, x3⟩ := NSWeightedTotalDegree.gen w hs P hP
  refine ⟨H, U, P₁, r, hH, ?_, hPe, hU, x3⟩
  have h6 : U ≠ 0 := left_ne_zero_of_mul (hPe ▸ hP)
  have hP1 : P₁ ≠ 0 := right_ne_zero_of_mul (hPe ▸ hP)
  rw [pred_iff_weightedTotalDegree_le] at hN ⊢
  rw [hPe, weightedTotalDegree_mul_eq_weightedTotalDegree h6 hP1] at hN
  have h2 : s * weightedTotalDegree w H ≤ s * (2 * M) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hs

end NSAux32
