import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldKappaMulMulAdd
import Arithmetic.ExplicitBounds.SubspaceTheorem.MvPolynomialTotalDegreeEqZero

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem eq_totalDegree_le_one (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (fn89 (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact mvPolynomial_totalDegree_le_one _)

theorem subOne_eq_totalDegree_le_sub_one (j : Fin N) :
    (subOnePow3 (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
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

theorem prod_mem_prodFin_eq (G : ℕ) (s : Finset (Fin q)) :
    (∏ f ∈ s, prodFinPow (N := N) (d := d) R G f).totalDegree ≤ q * N * G := by
  have h : ∀ f : Fin q, (prodFinPow (N := N) (d := d) R G f).totalDegree ≤ N * G := fun f =>
    (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_card_nsmul _ _ G fun i _ =>
        (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (mvPolynomial_totalDegree_le_one _)).trans_eq (mul_one G))).trans_eq (by simp)
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun f _ =>
      h f).trans ?_)
  rw [smul_eq_mul, mul_assoc]
  exact Nat.mul_le_mul_right _ (card_finset_fin_le s)

theorem absInl_totalDegree_le_mul_add (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ)
    (n2 : ℕ) (j₁ j₂ : Fin N) (e G n3 r : ℕ) (x : FinSubOne N q d) :
    (absInlEq29 R B arg47 M M₀ n2 j₁ j₂ e G n3 r x).totalDegree ≤ q * N * G + e + r + N + 3 := by
  have hX : ∀ l : FinSubOneFinSub N q d, (X l : MvPolynomial (FinSubOneFinSub N q d) R).totalDegree ≤ 1 :=
    mvPolynomial_totalDegree_le_one
  have h6 : ∀ l l' : FinSubOneFinSub N q d, (X l * X l' : MvPolynomial (FinSubOneFinSub N q d) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (FinSubOneFinSub N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have h8 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (FinSubOneFinSub N q d) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (subOnePow3 (q := q) (d := d) R j).totalDegree ≤ N - 1 :=
    subOne_eq_totalDegree_le_sub_one
  have hP := prod_mem_prodFin_eq (R := R) (N := N) (q := q) (d := d) G
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (FinSubOneFinSub.f670928 ρ); have := eq_totalDegree_le_one (d := d) B (arg47 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((h6 _ _).trans (by omega)))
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
      have := hP Finset.univ
      have := hX FinSubOneFinSub.fn235
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := h8 (M : R) r
      have := eq_totalDegree_le_one (d := d) B g i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (FinSubOneFinSub.u g i) : MvPolynomial (FinSubOneFinSub N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (FinSubOneFinSub.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [h8]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (FinSubOneFinSub.A g)
      have hw : (prodMemEraseProdFinDef (N := N) (d := d) R G g).totalDegree ≤ q * N * G := hP _
      omega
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
      exact (totalDegree_add _ _).trans (max_le ((h6 _ _).trans (by omega))
          ((h6 _ _).trans (by omega)))

end

theorem monotone_absZero4 (N q d t u : ℕ) : Monotone (absZeroEq12 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [absZeroEq12]
  · show absZeroEq12 N q d t u (j + 1) ≤ absZeroEq12 N q d t u (j + 1) + addMulMulAddDef N q d t +
      (d - 1) * (4 * (absZeroEq12 N q d t u (j + 1) + addMulMulAddDef N q d t) + 2 + mulAddOneMulKappa11 N q d t u)
    omega

theorem addMul_eq_pow_and_le_and_le (N q d t u : ℕ) : ∃ S : ℕ, addMulAddAddMulAddAdd N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    mulAddPowMul N q t ≤ S ∧ mulAddOne8 N q t ≤ S ∧ mulMulAddAdd N q d t ≤ S ∧ field25 N q d t ≤ S ∧ kappa9MulMulAdd N q t ≤ S ∧
    mulDefMulMul N q t ≤ S ∧ mulAbsZeroSub N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by
      omega, by
        omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem leImp6 : LeImpOne11 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := addMul_eq_pow_and_le_and_le N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have h6 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hq : q ≤ S := (Nat.le_mul_of_pos_right q (by omega)).trans hT
  have h8 : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  have hL : Fintype.card (FinSubOneFinSub N q d) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      mulDefMulMul N q t + q * (N * (N - 1)) + q + 8 := by
    simp only [FinSubOneFinSub, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mulDefMulMul]
    ring
  have hR : Fintype.card (FinSubOne N q d) = d * (N * (N - 1)) + d + 2 +
      q * (N * (N - 1)) + 4 := by
    simp only [FinSubOne, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hk]
  refine ⟨le_pow4 hS ?_, le_pow4 hS ?_, le_pow4 hS (by omega),
    le_pow4 hS (by omega), fun j hj => le_pow4 hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [absZeroEq13]; omega
    · have hj' : absZeroEq12 N q d t u (j + 1) ≤ absZeroEq12 N q d t u d := monotone_absZero4 N q d t u (by omega)
      have : absZeroEq13 N q d t u (j + 1) ≤ mulAbsZeroSub N q d t u (d + 1) := by
        simp only [absZeroEq13, mulAbsZeroSub, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B arg47 M M₀ n2 j₁ j₂ x
    refine (absInl_totalDegree_le_mul_add B arg47 M M₀ n2 j₁ j₂ _ _ _ _ x).trans
      (le_pow4 hS ?_)
    have h9 : q * N * mulAddSubMulAdd N q t ≤ S ^ 3 := (Nat.mul_le_mul hT
        ((mulAdd_le_kappaMul q t (by omega)).trans hG)).trans h2
    omega

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
