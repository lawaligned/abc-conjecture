import Arithmetic.ExplicitBounds.SubspaceTheorem.NullEqFin
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open MvPolynomial

theorem mvPolynomial_totalDegree_le_one {σ R : Type*} [CommSemiring R] (s : σ) :
    (X s : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

theorem mvPolynomial_totalDegree_eq_zero {σ R : Type*} [CommRing R] (n : ℤ) :
    (n : MvPolynomial σ R).totalDegree = 0 := by
  rw [← map_intCast (C : R →+* MvPolynomial σ R) n, totalDegree_C]

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem eq_totalDegree_le_one2 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (fn89 (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact mvPolynomial_totalDegree_le_one _)

theorem subOne_eq_totalDegree_le (j : Fin N) : (subOnePow3 (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (FinSubOneFinSub N q d) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [mvPolynomial_totalDegree_eq_zero, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => mvPolynomial_totalDegree_le_one _
    _ = N - 1 := by simp

theorem eq_mvPolynomial_finSub_totalDegree (f : Fin q) :
    (fn135 (d := d) R f : MvPolynomial (FinSubOneFinSub N q d) R).totalDegree ≤ q * N := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _f' ∈ Finset.univ.erase f, N := Finset.sum_le_sum fun f' _ =>
         (totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum fun i _ => mvPolynomial_totalDegree_le_one _).trans (by simp))
    _ ≤ ∑ _f' : Fin q, N := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = q * N := by simp

theorem absInl_totalDegree_le_mul (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ)
    (n2 : ℕ) (j₁ j₂ : Fin N) (e G r : ℕ) (x : FinSubOne N q d) :
    (absInlEqGtSub R B arg47 M M₀ n2 j₁ j₂ e G r x).totalDegree ≤ q * N * G + e + r + q * N + N + 2 := by
  have hX : ∀ l : FinSubOneFinSub N q d, (X l : MvPolynomial (FinSubOneFinSub N q d)
      R).totalDegree ≤ 1 := mvPolynomial_totalDegree_le_one
  have h6 : ∀ l l' : FinSubOneFinSub N q d, (X l * X l' : MvPolynomial (FinSubOneFinSub N q d)
      R).totalDegree ≤ 2 := fun l l' =>
    (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (FinSubOneFinSub N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have hxi : ∀ j : Fin N, (subOnePow3 (q := q) (d := d) R j).totalDegree ≤ N - 1 := subOne_eq_totalDegree_le
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨f, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (FinSubOneFinSub.f670928 ρ); have := eq_totalDegree_le_one2 (d := d) B (arg47 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((h6 _ _).trans (by
      omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (FinSubOneFinSub.f670928 ρ) : MvPolynomial (FinSubOneFinSub N q d) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (FinSubOneFinSub.f670928 ρ) : MvPolynomial (FinSubOneFinSub N q d) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX FinSubOneFinSub.fn55
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hp : (∏ f : Fin q, ∏ i : Fin N, (X (FinSubOneFinSub.u f i) : MvPolynomial (FinSubOneFinSub N q d) R) ^
          G).totalDegree ≤
          q * N * G := by
        refine (totalDegree_finsetProd _ _).trans ?_
        calc _ ≤ ∑ _f : Fin q, N * G := Finset.sum_le_sum fun f _ =>
               (totalDegree_finsetProd _ _).trans
              ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
                (Nat.mul_le_mul_left G (hX _))).trans (by simp))
          _ = q * N * G := by simp [mul_assoc]
      have := hX FinSubOneFinSub.fn235
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have hp := totalDegree_pow (C (M : R) : MvPolynomial (FinSubOneFinSub N q d) R) r
      rw [hC, mul_zero] at hp
      have := eq_totalDegree_le_one2 (d := d) B f i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (FinSubOneFinSub.u f i) : MvPolynomial (FinSubOneFinSub N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (FinSubOneFinSub.y' f i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      refine totalDegree_finsetSum_le fun f _ => (totalDegree_mul _ _).trans ?_
      have := hX (FinSubOneFinSub.A f); have := eq_mvPolynomial_finSub_totalDegree (R := R) (N := N) (d := d) f; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h6 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h6 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((h6 _ _).trans (by omega)) ((h6 _ _).trans (by
          omega)))

end

theorem monotone_absZero2 (N q d t u : ℕ) : Monotone (absZeroEq16 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [absZeroEq16]
  · show absZeroEq16 N q d t u (j + 1) ≤ absZeroEq16 N q d t u (j + 1) + mulPowAddOneMul N q d t +
      (d - 1) * (4 * (absZeroEq16 N q d t u (j + 1) + mulPowAddOneMul N q d t) + 2 + mulAddOne9 N q d t u)
    omega

theorem addMul_eq_pow_and (N q d t u : ℕ) : ∃ S : ℕ, addMulAddAddMulPowAdd N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    mulAddPowMul2 N q t ≤ S ∧ mulAddOne12 N q t ≤ S ∧ mulAddMulMulPowAdd N q d t ≤ S ∧ mulAddPowAddOne N q d t ≤ S ∧ mulAddSubMul N q t ≤ S ∧
    mulAbsZeroSubOneAdd N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega⟩

theorem le_pow4 {x S : ℕ} (hS : 10 ≤ S) (hx : x ≤ 9 * S ^ 3) : x ≤ S ^ 8 :=
  calc x ≤ 9 * S ^ 3 := hx
    _ ≤ S * S ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = S ^ 4 := by ring
    _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)

theorem leImp5 : LeImpOne12 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hg⟩ := addMul_eq_pow_and N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have h6 : q * N ≤ S ^ 3 := (Nat.mul_le_mul hq hN).trans h2
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have h8 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have h9 : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  rw [hk]
  refine ⟨le_pow4 hS ?_, le_pow4 hS ?_, le_pow4 hS (by omega),
    le_pow4 hS (by omega), fun j hj => le_pow4 hS ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · rcases j with _ | j
    · simp only [absZeroEq20]; omega
    · have hj' : absZeroEq16 N q d t u (j + 1) ≤ absZeroEq16 N q d t u d := monotone_absZero2 N q d t u (by omega)
      have : absZeroEq20 N q d t u (j + 1) ≤ mulAbsZeroSubOneAdd N q d t u (d + 1) := by
        simp only [absZeroEq20, mulAbsZeroSubOneAdd, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B arg47 M M₀ n2 j₁ j₂ x
    refine (absInl_totalDegree_le_mul B arg47 M M₀ n2 j₁ j₂ _ _ _ x).trans (le_pow4 hS ?_)
    have h10 : q * N * mulAddSubMul N q t ≤ S ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul hq hN) hG).trans (by rw [pow_three, mul_assoc])
    omega

end ExplicitBounds2.SubspaceTheorem2
