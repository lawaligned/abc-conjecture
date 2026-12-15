import Arithmetic.ExplicitBounds.NSOneAlgebraMap.LeftMulMatrixPowerBasisBasis
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.SumMemLeAddOnePowMulExp
import Arithmetic.ExplicitBounds.NormEqNormMap

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K]

private theorem one_eq_one10 : house (1 : K) = 1 := by
  simpa using house_intCast (K := K) 1

private theorem sumMem_zero_eq_zero2 : sumMemSupportSumMem (0 : (𝓞 K)[X][X]) = 0 := by
  simp [sumMemSupportSumMem]

private theorem sumMem_sub_eq_sumMem5 (P : (𝓞 K)[X][X]) : sumMemSupportSumMem (-P) = sumMemSupportSumMem P := by
  simp [sumMemSupportSumMem, house]

private theorem sumMem_one_le_one : sumMemSupportSumMem (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using sumMem_pow_le_sumMem_pow (1 : (𝓞 K)[X][X]) 0

private theorem sumMem_pow_le_one (k : ℕ) : sumMemSupportSumMem ((X : (𝓞 K)[X][X]) ^ k) ≤ 1 := by
  have hX : sumMemSupportSumMem (X : (𝓞 K)[X][X]) ≤ 1 := by
    simp only [sumMemSupportSumMem, support_X, Finset.sum_singleton, coeff_X_one]
    rw [← C_1, support_C one_ne_zero, Finset.sum_singleton, coeff_C_zero]
    simp [one_eq_one10]
  refine (sumMem_pow_le_sumMem_pow X k).trans ?_
  rw [max_eq_left hX, one_pow]

private theorem sumMem_coeff_le_sumMem (P : (𝓞 K)[X][X]) (i : ℕ) : sumMemSupportSumMem (C (P.coeff i)) ≤
    sumMemSupportSumMem P := by
  rw [sumMem_eq_sum_mem5]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support,
        house (((P.coeff i).coeff j : 𝓞 K) : K))
      (fun i _ => Finset.sum_nonneg fun j _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using zero_le_sumMem10 P

private theorem sumMem_sub_le_sumMem_add_sumMem (P Q : (𝓞 K)[X][X]) : sumMemSupportSumMem (P - Q) ≤
    sumMemSupportSumMem P + sumMemSupportSumMem Q := by
  rw [sub_eq_add_neg, ← sumMem_sub_eq_sumMem5 Q]
  exact sumMem_add_le_sumMem_add_sumMem4 P (-Q)

private theorem sumMem_prod_mem_le_prod_mem_sumMem {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    sumMemSupportSumMem (∏ i ∈ s, F i) ≤ ∏ i ∈ s, sumMemSupportSumMem (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sumMem_one_le_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (sumMem_mul_le_sumMem_mul_sumMem4 _ _).trans (mul_le_mul_of_nonneg_left ih (zero_le_sumMem10 _))

private theorem sumMem_mod_le_sumMem {g : (𝓞 K)[X][X]} (hg : g.Monic) (P : (𝓞 K)[X][X]) :
    sumMemSupportSumMem (P %ₘ g) ≤ sumMemSupportSumMem P * (1 + sumMemSupportSumMem g) ^ P.natDegree := by
  have h1 : 1 ≤ 1 + sumMemSupportSumMem g := le_add_of_nonneg_right (zero_le_sumMem10 g)
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hlt : P.degree < g.degree
    · rw [(modByMonic_eq_self_iff hg).mpr hlt]
      exact le_mul_of_one_le_right (zero_le_sumMem10 P) (one_le_pow₀ h1)
    have h6 : g.natDegree ≤ P.natDegree := natDegree_le_natDegree (not_lt.mp hlt)
    have hP0 : P ≠ 0 := by
      rintro rfl
      exact hlt (by rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (by simpa using hg.ne_zero))
    set T := C P.leadingCoeff * X ^ (P.natDegree - g.natDegree) * g with hT
    set Q := P - T with hQ
    have h8 : P %ₘ g = Q %ₘ g := by
      rw [hQ, sub_modByMonic, (modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_left g _), sub_zero]
    have h9 : sumMemSupportSumMem Q ≤ sumMemSupportSumMem P * (1 + sumMemSupportSumMem g) := by
      have h10 : sumMemSupportSumMem T ≤ sumMemSupportSumMem P * sumMemSupportSumMem g := by
        refine (sumMem_mul_le_sumMem_mul_sumMem4 _ _).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_sumMem10 g))
        refine (sumMem_mul_le_sumMem_mul_sumMem4 _ _).trans ?_
        calc sumMemSupportSumMem (C P.leadingCoeff) * sumMemSupportSumMem (X ^ (P.natDegree - g.natDegree))
            ≤ sumMemSupportSumMem P * 1 := mul_le_mul (sumMem_coeff_le_sumMem P _) (sumMem_pow_le_one _)
              (zero_le_sumMem10 _) (zero_le_sumMem10 _)
          _ = sumMemSupportSumMem P := mul_one _
      calc sumMemSupportSumMem Q ≤ sumMemSupportSumMem P + sumMemSupportSumMem T := sumMem_sub_le_sumMem_add_sumMem P T
        _ ≤ sumMemSupportSumMem P + sumMemSupportSumMem P * sumMemSupportSumMem g := by linarith
        _ = sumMemSupportSumMem P * (1 + sumMemSupportSumMem g) := by ring
    by_cases h11 : Q = 0
    · rw [h8, h11, zero_modByMonic, sumMem_zero_eq_zero2]
      exact mul_nonneg (zero_le_sumMem10 P) (pow_nonneg (zero_le_one.trans h1) _)
    have h14 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have h15 : T ≠ 0 := mul_ne_zero (by simpa using h14) hg.ne_zero
    have h16 : T.natDegree = P.natDegree := by
      rw [hT, natDegree_mul (by simpa using h14) hg.ne_zero, natDegree_C_mul_X_pow _ _ h14]
      omega
    have h17 : T.leadingCoeff = P.leadingCoeff := by
      simp [hT, hg.leadingCoeff]
    have h18 : Q.natDegree < n := by
      rw [← h]
      refine natDegree_lt_natDegree h11 (degree_sub_lt_left ?_ hP0 h17.symm)
      rw [degree_eq_natDegree hP0, degree_eq_natDegree h15, h16]
    rw [h8]
    calc sumMemSupportSumMem (Q %ₘ g) ≤ sumMemSupportSumMem Q * (1 + sumMemSupportSumMem g) ^ Q.natDegree := ih _ h18 Q rfl
      _ ≤ sumMemSupportSumMem P * (1 + sumMemSupportSumMem g) * (1 + sumMemSupportSumMem g) ^ (n - 1) :=
        mul_le_mul h9 (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg (zero_le_one.trans h1) _)
          (mul_nonneg (zero_le_sumMem10 P) (zero_le_one.trans h1))
      _ = sumMemSupportSumMem P * (1 + sumMemSupportSumMem g) ^ n := by
        rw [mul_assoc, ← pow_succ']
        congr 2
        omega

private theorem one_add_le_exp {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ Real.exp a) : 1 + x ≤
    Real.exp (1 + a) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem mul_add_mul_one_add_mul_add {n d m L Λ : ℝ} (hn : 0 ≤ n) (hnd : n ≤ d) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (hΛ : 0 ≤ Λ) :
    n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ)) ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
  have hd : 0 ≤ d := hn.trans hnd
  calc n * n + n * (1 + 2 * m + L + (m + n) * (3 + 6 * d + Λ))
      ≤ d * d + d * (1 + 2 * m + L + (m + d) * (3 + 6 * d + Λ)) := by gcongr
    _ ≤ (m + d + 2) ^ 5 * (L + Λ + 1) := by
      rw [← sub_nonneg]
      ring_nf
      positivity

theorem log_max_one_leftMul {δ m : ℕ} {Λ L : ℝ} (M : Struct30 K δ Λ) (A : (𝓞 K)[X][X])
    (hA : Sized A m L) (j k : ℕ) :
    Real.log (max 1 (house ((((leftMulMatrixPowerBasis'Basis M.g A M.monic).coeff j).coeff k : 𝓞 K) : K))) ≤
      (m + δ + 2) ^ 5 * (L + Λ + 1) := by
  classical
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((M.sized.1.2 0).2 0)
  set N := M.g.natDegree with hN
  set H := sumMemSupportSumMem M.g with x2
  set E := sumMemSupportSumMem A * (1 + H) ^ (m + N) with hE
  have h6 : 0 ≤ H := zero_le_sumMem10 M.g
  have h8 : 1 ≤ 1 + H := le_add_of_nonneg_right h6
  have h9 : 0 ≤ E := mul_nonneg (zero_le_sumMem10 A) (pow_nonneg (zero_le_one.trans h8) _)
  set Mat := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' M.monic).basis
      (AdjoinRoot.mk M.g A) with h10
  have hentry : ∀ i l, sumMemSupportSumMem (C (Mat i l)) ≤ E := by
    intro i l
    rw [h10, leftMulMatrix_powerBasis'_basis_eq_mul_pow_mod]
    refine (sumMem_coeff_le_sumMem _ _).trans ((sumMem_mod_le_sumMem M.monic _).trans ?_)
    have h11 : (A * X ^ (l : ℕ)).natDegree ≤ m + N :=
      natDegree_mul_le.trans (add_le_add hA.1 ((natDegree_X_pow_le _).trans l.is_lt.le))
    refine mul_le_mul ?_ (pow_le_pow_right₀ h8 h11) (pow_nonneg (zero_le_one.trans h8) _)
      (zero_le_sumMem10 A)
    calc sumMemSupportSumMem (A * X ^ (l : ℕ)) ≤ sumMemSupportSumMem A * 1 :=
          (sumMem_mul_le_sumMem_mul_sumMem4 _ _).trans (mul_le_mul_of_nonneg_left (sumMem_pow_le_one _)
              (zero_le_sumMem10 A))
      _ = sumMemSupportSumMem A := mul_one _
  have hchar : ∀ i l, sumMemSupportSumMem (Mat.charmatrix i l) ≤ 1 + E := by
    intro i l
    rw [Matrix.charmatrix_apply]
    refine (sumMem_sub_le_sumMem_add_sumMem _ _).trans (add_le_add ?_ (hentry i l))
    by_cases h14 : i = l
    · simpa [h14] using sumMem_pow_le_one (K := K) 1
    · simp [Matrix.diagonal_apply_ne _ h14, sumMem_zero_eq_zero2]
  have h15 : sumMemSupportSumMem (leftMulMatrixPowerBasis'Basis M.g A M.monic) ≤ N.factorial * (1 + E) ^ N := by
    rw [leftMulMatrixPowerBasis'Basis, ← h10, Matrix.charpoly, Matrix.det_apply]
    refine (Finset.le_sum_of_subadditive sumMemSupportSumMem sumMem_zero_eq_zero2.le sumMem_add_le_sumMem_add_sumMem4 _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' M.monic).dim), (1 + E) ^ N :=
          Finset.sum_le_sum fun σ _ => by
            have h16 : sumMemSupportSumMem (∏ i, Mat.charmatrix (σ i) i) ≤ (1 + E) ^ N := by
              refine (sumMem_prod_mem_le_prod_mem_sumMem _ _).trans ?_
              calc ∏ i, sumMemSupportSumMem (Mat.charmatrix (σ i) i)
                  ≤ ∏ _i : Fin (AdjoinRoot.powerBasis' M.monic).dim, (1 + E) :=
                    Finset.prod_le_prod₀ (fun i _ => zero_le_sumMem10 _) fun i _ => hchar _ _
                _ = (1 + E) ^ N := by simp [hN]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · simpa [hs] using h16
            · simpa [hs, Units.smul_def, sumMem_sub_eq_sumMem5] using h16
      _ = N.factorial * (1 + E) ^ N := by simp [hN, Fintype.card_perm, Fintype.card_fin]
  have hδ : (N : ℝ) ≤ δ := by exact_mod_cast M.degree
  have h17 : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ Real.exp x := fun x _ => by
    linarith [Real.add_one_le_exp x]
  have h18 : H ≤ Real.exp (2 + 6 * δ + Λ) := by
    have hs := sumMem_le_add_one_pow_mul_exp M.sized.1
    push_cast at hs
    have h19 : (2 : ℝ) * δ ^ 3 + 1 ≤ Real.exp (1 + 3 * δ) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h20 : ((δ : ℝ) + 1) ^ 3 ≤ Real.exp (3 * δ) := by
        rw [show (3 : ℝ) * δ = ((3 : ℕ) : ℝ) * δ by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (h17 _ (by positivity)) 3
      calc (2 : ℝ) * δ ^ 3 + 1 ≤ 2 * (δ + 1) ^ 3 := by
            rw [← sub_nonneg]; ring_nf; positivity
        _ ≤ Real.exp 1 * Real.exp (3 * δ) := mul_le_mul h2 h20 (by positivity) (by positivity)
        _ = Real.exp (1 + 3 * δ) := (Real.exp_add _ _).symm
    calc H ≤ (2 * (δ : ℝ) ^ 3 + 1) ^ 2 * Real.exp Λ := hs
      _ ≤ Real.exp (1 + 3 * δ) ^ 2 * Real.exp Λ := by gcongr
      _ = Real.exp (2 + 6 * δ + Λ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have h22 : sumMemSupportSumMem A ≤ Real.exp (2 * m + L) := by
    calc sumMemSupportSumMem A ≤ ((m : ℝ) + 1) ^ 2 * Real.exp L := by exact_mod_cast sumMem_le_add_one_pow_mul_exp hA
      _ ≤ Real.exp m ^ 2 * Real.exp L := by gcongr; exact h17 _ (by positivity)
      _ = Real.exp (2 * m + L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  set c : ℝ := 3 + 6 * δ + Λ with hc
  set F : ℝ := 1 + 2 * m + L + (m + N) * c with hF
  have h24 : 1 + H ≤ Real.exp c := by
    rw [hc, show (3 : ℝ) + 6 * δ + Λ = 1 + (2 + 6 * δ + Λ) by ring]
    exact one_add_le_exp (by positivity) h18
  have h25 : 1 + E ≤ Real.exp F := by
    rw [hF, show (1 : ℝ) + 2 * m + L + (m + N) * c = 1 + (2 * m + L + (m + N) * c) by ring]
    refine one_add_le_exp (by positivity) ?_
    calc E ≤ Real.exp (2 * m + L) * Real.exp c ^ (m + N) :=
          mul_le_mul h22 (pow_le_pow_left₀ (zero_le_one.trans h8) h24 _)
            (pow_nonneg (zero_le_one.trans h8) _) (Real.exp_pos _).le
      _ = Real.exp (2 * m + L + (m + N) * c) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have h26 : (N.factorial : ℝ) ≤ Real.exp (N * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (by positivity)
          (by linarith [h17 N (by positivity)]) N
      _ = Real.exp (N * N) := by rw [← Real.exp_nat_mul]
  have h27 : (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) := by
    calc (N.factorial : ℝ) * (1 + E) ^ N ≤ Real.exp (N * N) * Real.exp F ^ N :=
          mul_le_mul h26 (pow_le_pow_left₀ (by positivity) h25 N) (by positivity)
              (Real.exp_pos _).le
      _ = Real.exp (N * N + N * F) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp ((m + δ + 2) ^ 5 * (L + Λ + 1)) :=
          Real.exp_le_exp.mpr (mul_add_mul_one_add_mul_add (by positivity) hδ (by positivity) hL hΛ)
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp (by positivity))
    ((coeff_le_sumMem4 _ j k).trans (h15.trans h27))

end ExplicitBounds2.NSOneAlgebraMap
