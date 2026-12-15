import Arithmetic.ExplicitBounds.SubspaceTheorem.AbsInlKappa13KappaMul
import Arithmetic.ExplicitBounds.SubspaceTheorem.MvPolynomialTotalDegreeEqZero
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d r₁ : ℕ}

theorem sumFin_eq_totalDegree_le (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (sumFinMulDefFin (d := d) (r₁ := r₁) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact mvPolynomial_totalDegree_le_one _)

theorem subOne_eq_totalDegree_le2 (j : Fin N) :
    (subOnePow4 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (FinSubOne3 N q d r₁) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [mvPolynomial_totalDegree_eq_zero, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => mvPolynomial_totalDegree_le_one _
    _ = N - 1 := by simp

theorem prod_mem_mvPolynomial_finSub {G : FinImpFinAddOne N q r₁ → ℕ} {boolCubeImpFinBoolCubeAdd : ℕ} (hG : ∀ g, G g ≤ boolCubeImpFinBoolCubeAdd)
    (s : Finset (FinImpFinAddOne N q r₁)) :
    (∏ g ∈ s, (X (FinSubOne3.u g) : MvPolynomial (FinSubOne3 N q d r₁) R) ^ G g).totalDegree ≤
      Fintype.card (FinImpFinAddOne N q r₁) * boolCubeImpFinBoolCubeAdd := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ g ∈ s, G g := Finset.sum_le_sum fun g _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (mvPolynomial_totalDegree_le_one _)).trans (by
            rw [mul_one]))
    _ ≤ ∑ g : FinImpFinAddOne N q r₁, G g := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ ≤ ∑ _g : FinImpFinAddOne N q r₁, boolCubeImpFinBoolCubeAdd := Finset.sum_le_sum fun g _ => hG g
    _ = Fintype.card (FinImpFinAddOne N q r₁) * boolCubeImpFinBoolCubeAdd := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem absInl_totalDegree_le_card (B : Fin q → Matrix (Fin N) (Fin N) R) (arg47 : Fin d → Fin q) (M M₀ : ℤ)
    (h6 : ℕ) (j₁ j₂ : Fin N) (e : ℕ) (G : FinImpFinAddOne N q r₁ → ℕ) (h8 boolCubeImpFinBoolCubeAdd : ℕ) (hG : ∀ g, G g ≤ boolCubeImpFinBoolCubeAdd)
    (x : FinSubOne2 N q d r₁) :
    (absInlEq28 R B arg47 M M₀ h6 j₁ j₂ e G h8 x).totalDegree ≤
      Fintype.card (FinImpFinAddOne N q r₁) * boolCubeImpFinBoolCubeAdd + e + r₁ + N + 3 := by
  have hX : ∀ l : FinSubOne3 N q d r₁, (X l : MvPolynomial (FinSubOne3 N q d r₁) R).totalDegree ≤ 1 :=
    mvPolynomial_totalDegree_le_one
  have h9 : ∀ l l' : FinSubOne3 N q d r₁, (X l * X l' : MvPolynomial (FinSubOne3 N q d r₁)
      R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (FinSubOne3 N q d r₁) R).totalDegree = 0 := fun a =>
      totalDegree_C a
  have h10 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (FinSubOne3 N q d r₁) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (subOnePow4 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 :=
    subOne_eq_totalDegree_le2
  have hP := prod_mem_mvPolynomial_finSub (R := R) (d := d) hG
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (FinSubOne3.f670928 ρ); have := sumFin_eq_totalDegree_le (d := d) (r₁ := r₁) B (arg47 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((h9 _ _).trans (by
      omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (FinSubOne3.f670928 ρ) : MvPolynomial (FinSubOne3 N q d r₁) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (FinSubOne3.f670928 ρ) : MvPolynomial (FinSubOne3 N q d r₁) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX FinSubOne3.fn55
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX FinSubOne3.fn235
      omega
  · have hgi : (g.2 i : ℕ) ≤ r₁ := Nat.lt_succ_iff.1 (g.2 i).isLt
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := h10 (M : R) r₁
      have := sumFin_eq_totalDegree_le (d := d) (r₁ := r₁) B g.1 i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (FinSubOne3.u g) : MvPolynomial (FinSubOne3 N q d r₁) R) (g.2 i : ℕ)).trans
        (Nat.mul_le_mul_left (g.2 i : ℕ) (hX _))
      have := hX (FinSubOne3.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [h10]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (FinSubOne3.A g)
      have hw : (prodMemErasePowDef (d := d) R G g).totalDegree ≤ Fintype.card (FinImpFinAddOne N q r₁) * boolCubeImpFinBoolCubeAdd := hP _
      omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h9 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h9 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((h9 _ _).trans (by omega)) ((h9 _ _).trans (by
          omega)))

end

theorem kappaMul_le_kappa15 (N q t : ℕ) (g : FinImpFinAddOne N q (kappa5 N t)) : kappa9MulSumSubOne N q t g ≤ kappa15 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * kappa5 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, kappa5 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * kappa5 N t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold kappa9MulSumSubOne kappa15
  calc kappa9 N q t * (∑ i, (g.2 i : ℕ) - 1) - kappa8 N q ≤ kappa9 N q t * (∑ i, (g.2 i : ℕ) -
         1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (by omega)
    _ = kappa9 N q t * N * kappa5 N t := by rw [mul_assoc]

theorem monotone_kappa18 (N q d t u : ℕ) : Monotone (kappa18 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [kappa18]
  · show kappa18 N q d t u (j + 1) ≤ kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u)
    omega

theorem kappa22_eq_pow_and (N q d t u : ℕ) : ∃ S : ℕ, kappa22 N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤
    S ∧
    kappa10 N q t ≤ S ∧ kappa5 N t ≤ S ∧ kappa12 N q d t ≤ S ∧ kappa13 N q d t ≤ S ∧ kappa15 N q t ≤ S ∧
    kappa20 N q t ≤ S ∧ kappa19 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega,
    by omega⟩

theorem leImp3 : LeImpOne15 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := kappa22_eq_pow_and N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have h8 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have h9 : kappa20 N q t * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hT hNN').trans (by
      rw [pow_three])
  have hcard : Fintype.card (FinImpFinAddOne N q (kappa5 N t)) = kappa20 N q t := by
    simp [FinImpFinAddOne, kappa20]
  have hL : Fintype.card (FinSubOne3 N q d (kappa5 N t)) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      kappa20 N q t + kappa20 N q t * (N * (N - 1)) + kappa20 N q t + 8 := by
    simp only [FinSubOne3, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  have hR : Fintype.card (FinSubOne2 N q d (kappa5 N t)) = d * (N * (N - 1)) + d + 2 +
      kappa20 N q t * (N * (N - 1)) + 4 := by
    simp only [FinSubOne2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  rw [hk]
  refine ⟨le_pow4 hS ?_, le_pow4 hS ?_, le_pow4 hS (by omega),
    le_pow4 hS (by omega), fun j hj => le_pow4 hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [absZeroEqGtKappa12]; omega
    · have hj' : kappa18 N q d t u (j + 1) ≤ kappa18 N q d t u d := monotone_kappa18 N q d t u (by omega)
      have : absZeroEqGtKappa12 N q d t u (j + 1) ≤ kappa19 N q d t u (d + 1) := by
        simp only [absZeroEqGtKappa12, kappa19, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B arg47 M M₀ h6 j₁ j₂ x
    refine (absInl_totalDegree_le_card B arg47 M M₀ h6 j₁ j₂ _ _ _ _ (kappaMul_le_kappa15 N q t) x).trans
      (le_pow4 hS ?_)
    have h10 : kappa20 N q t * kappa15 N q t ≤ S ^ 3 := (Nat.mul_le_mul hT hG).trans h2
    rw [hcard]
    omega

theorem fieldNumber3 : FieldNumberFieldFinImpMatrix := by
  intro F _ _ q N B
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB : 0 ≤ Real.log (maxOneISup B) := Real.log_nonneg (le_max_left _ _)
  refine ⟨hD, ?_⟩
  unfold oneAddLog
  linarith

end ExplicitBounds2.SubspaceTheorem2
