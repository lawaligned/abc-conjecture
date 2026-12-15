import Arithmetic.ExplicitBounds.Curves.MapAlgebraMapAbbrev
import Arithmetic.ExplicitBounds.SumMemSupportCoeffTheorem

noncomputable section

namespace ExplicitBounds2.Curves

open NumberField Polynomial Arithmetic2.D

def mulAddOnePowMul (a N _d : ℕ) : ℕ :=
  2 * (N + 1) ^ 2 * (a * N + N + 1)

section Sec78

variable {F : Type} [Field F] [NumberField F]

private theorem sumMem_pow_le_card {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i j, sumMemSupportCoeffTheorem (M i j) ≤ B) (k : ℕ) (i j : n) :
    sumMemSupportCoeffTheorem ((M ^ k) i j) ≤ (Fintype.card n * B) ^ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs
    · exact sumMem_one_mvPolynomial_fin
    · simp [sumMem_zero_mvPolynomial_fin]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc sumMemSupportCoeffTheorem (∑ l, (M ^ k) i l * M l j)
        ≤ ∑ _l : n, (Fintype.card n * B) ^ k * B :=
          (sumMem_sum_mem_le2 _ _).trans <| Finset.sum_le_sum fun l _ =>
            (sumMem_mul_le_sumMem3 _ _).trans <|
              mul_le_mul (ih i l) (hB l j) (zero_le_sumMem2 _) (by positivity)
      _ = (Fintype.card n * B) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          ring

private theorem sumMem_det_le_card {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ}
    (hB : ∀ i j, sumMemSupportCoeffTheorem (M i j) ≤ B) :
    sumMemSupportCoeffTheorem M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc sumMemSupportCoeffTheorem (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n :=
        (sumMem_sum_mem_le2 _ _).trans <| Finset.sum_le_sum fun σ _ =>
          (sumMem_smul_le_sumMem2 _ _).trans <| (sumMem_prod_mem_le3 _ _).trans <| by
            rw [← Finset.card_univ, ← Finset.prod_const]
            exact Finset.prod_le_prod₀ (fun i _ => zero_le_sumMem2 _) fun i _ => hB _ _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem sumMem_pow_mod_coeff (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) {k i : ℕ} (hk : k ≤ G.natDegree) (hi : i < G.natDegree) :
    sumMemSupportCoeffTheorem ((X ^ k %ₘ G).coeff i) ≤
      1 + ∑ l ∈ Finset.range (G.natDegree + 1), sumMemSupportCoeffTheorem (G.coeff l) := by
  have hS : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), sumMemSupportCoeffTheorem (G.coeff l) :=
    Finset.sum_nonneg fun l _ => zero_le_sumMem2 _
  have h6 : sumMemSupportCoeffTheorem ((X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).coeff i) ≤ 1 := by
    rw [coeff_X_pow]
    split_ifs
    · exact sumMem_one_mvPolynomial_fin
    · simp [sumMem_zero_mvPolynomial_fin]
  rcases hk.lt_or_eq with hk | hk
  · rw [(modByMonic_eq_self_iff hG).2 (by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hk)]
    linarith
  · have h8 : (X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).degree = G.degree := by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero, hk]
    have h9 : (X ^ k - G).degree < G.degree := h8 ▸
      degree_sub_lt_left h8 (monic_X_pow k).ne_zero
        (by rw [(monic_X_pow k).leadingCoeff, hG.leadingCoeff])
    rw [(div_modByMonic_unique 1 (X ^ k - G) hG ⟨by ring, h9⟩).2, coeff_sub, sub_eq_add_neg]
    refine (sumMem_add_le_sumMem2 _ _).trans ?_
    rw [sumMem_sub_eq_sumMem]
    have := Finset.single_le_sum (f := fun l => sumMemSupportCoeffTheorem (G.coeff l))
      (fun l _ => zero_le_sumMem2 _) (Finset.mem_range.2 (by omega : i < G.natDegree + 1))
    linarith

private theorem sumMem_leftMulMatrix_powerBasis'_basis (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    sumMemSupportCoeffTheorem
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) i j) ≤
      1 + ∑ k ∈ Finset.range (G.natDegree + 1), sumMemSupportCoeffTheorem (G.coeff k) := by
  have hj : (j : ℕ) + 1 ≤ G.natDegree := j.isLt
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
    ← pow_succ', ← AdjoinRoot.mk_X, ← map_pow]
  have h6 : (AdjoinRoot.powerBasis' hG).basis.repr (AdjoinRoot.mk G (X ^ ((j : ℕ) + 1))) i =
      (X ^ ((j : ℕ) + 1) %ₘ G).coeff i :=
    (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])
  rw [h6]
  exact sumMem_pow_mod_coeff G hG hj i.isLt

end Sec78

private theorem sum_mem_range_add4 (N : ℕ) {s B : ℝ} (hs : 1 ≤ s) (hB0 : 0 ≤ B)
    (hB : B ≤ 1 + (N + 1) * s) :
    ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k ≤ ((N + 1) * (N + 2) * s) ^ (N + 1) := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have h6 : 1 ≤ (N + 1) * (N + 2) * s := by nlinarith
  have hNB : N * B ≤ (N + 1) * (N + 2) * s := by nlinarith
  calc ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k
      ≤ ∑ _k ∈ Finset.range (N + 1), s * ((N + 1) * (N + 2) * s) ^ N :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) hNB k).trans
            (pow_le_pow_right₀ h6 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))) (by linarith)
    _ = (N + 1) * s * ((N + 1) * (N + 2) * s) ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((N + 1) * (N + 2) * s) * ((N + 1) * (N + 2) * s) ^ N :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := (pow_succ' _ _).symm

private theorem log_max_one_le_mulAdd_mul_one {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ mulAddOnePowMul a N d * (1 + L) := by
  set Q : ℕ := (N + 1) * (N + 2) * (a * N + 1) ^ 2 with h6
  set e : ℕ := N * (N + 1) with h8
  have hF0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h9 : (0 : ℝ) < Q := by rw [h6]; positivity
  have hK0 : (0 : ℝ) < ((N.factorial * Q ^ e : ℕ) : ℝ) := by push_cast; positivity
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e := by
    refine max_le ?_ hx
    have hK1 : (1 : ℝ) ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos N) (by positivity))
    exact one_le_mul_of_one_le_of_one_le hK1 hE
  have h2 : Real.log (max 1 x) ≤ Real.log N.factorial + e * Real.log Q + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log N.factorial + e * Real.log Q + e * L := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hF0.ne' (by positivity),
            Real.log_pow, Real.log_pow, Real.log_exp]
  have h10 : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ n := fun n => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hfac : Real.log N.factorial ≤ (N : ℝ) * N := by
    have hle : N.factorial ≤ (N + 1) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
    calc Real.log N.factorial ≤ Real.log (((N + 1) ^ N : ℕ) : ℝ) :=
          Real.log_le_log hF0 (by exact_mod_cast hle)
      _ = N * Real.log ((N : ℝ) + 1) := by push_cast; rw [Real.log_pow]
      _ ≤ N * N := mul_le_mul_of_nonneg_left (h10 N) (Nat.cast_nonneg N)
  have h11 : Real.log Q ≤ 2 * (a : ℝ) * N + 2 * N + 1 := by
    have h3 := h10 N
    have h4 := h10 (N + 1)
    have h5 := h10 (a * N)
    rw [h6]
    push_cast at h4 h5 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have h14 : Real.log ((N : ℝ) + 2) ≤ N + 1 := by
      rw [show (N : ℝ) + 2 = N + 1 + 1 by ring]
      exact h4
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hA : Real.log N.factorial + e * Real.log Q ≤
      (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have := mul_le_mul_of_nonneg_left h11 he0
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h15 : (e : ℝ) = N * (N + 1) := by rw [h8]; push_cast; ring
  have h16 : (mulAddOnePowMul a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [h15]
    unfold mulAddOnePowMul
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have h17 : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have h18 : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [h16]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 h17) hL]

theorem log_max_one_normMv :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L →
      MonicNatDegree_eqNatDegree a N G → H.natDegree ≤ N →
      (∀ i, (H.coeff i).totalDegree ≤ a * N) →
      (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      ∀ m, Real.log (max 1 (house (((normMvPolynomialFinTheoremCommRing G H).coeff m : 𝓞 F) : F))) ≤ mulAddOnePowMul a
        N d * (1 + L) := by
  intro a N d F _ _ _ G H L hL hG hHN x2 x3 hHL m
  have h6 : G.natDegree = N := hG.natDegree_eq
  set s : ℝ := ((a * N + 1) ^ 2 : ℕ) * Real.exp L with h8
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) (Real.one_le_exp hL)
  have h9 k : sumMemSupportCoeffTheorem (G.coeff k) ≤ s :=
    sumMem_le_add_one _ (coeff_totalDegree_le_mul hG k) (x3 k)
  have h10 k : sumMemSupportCoeffTheorem (H.coeff k) ≤ s := sumMem_le_add_one _ (x2 k) (hHL k)
  set B : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), sumMemSupportCoeffTheorem (G.coeff k)
  have hB0 : 0 ≤ B :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => zero_le_sumMem2 _)
  have h11 : B ≤ 1 + (N + 1) * s := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) fun k _ => h9 k
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    linarith
  let P := AdjoinRoot.powerBasis' hG.monic
  have hcard : Fintype.card (Fin P.dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, h6]
  have hM i j : sumMemSupportCoeffTheorem (Algebra.leftMulMatrix P.basis (AdjoinRoot.root G) i j) ≤ B := by
    simpa only [h6] using sumMem_leftMulMatrix_powerBasis'_basis G hG.monic i j
  have hP i j : sumMemSupportCoeffTheorem (Algebra.leftMulMatrix P.basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k := by
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, aeval_eq_sum_range' (Nat.lt_succ_of_le hHN),
      Matrix.sum_apply]
    refine (sumMem_sum_mem_le2 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (sumMem_mul_le_sumMem3 _ _).trans
      (mul_le_mul (h10 k) ?_ (zero_le_sumMem2 _) (by positivity))
    simpa only [hcard] using sumMem_pow_le_card _ hB0 hM k i j
  have h14 : sumMemSupportCoeffTheorem (normMvPolynomialFinTheoremCommRing G H) ≤
      N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N := by
    simpa only [hcard, normMvPolynomialFinTheoremCommRing, ← Algebra.norm_eq_matrix_det] using
      sumMem_det_le_card _ hP
  refine log_max_one_le_mulAdd_mul_one a N d hL ?_
  calc house (((normMvPolynomialFinTheoremCommRing G H).coeff m : 𝓞 F) : F)
      ≤ N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N :=
        (coeff_le_sumMem2 _ m).trans h14
    _ ≤ N.factorial * (((N + 1) * (N + 2) * s) ^ (N + 1)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (sum_mem_range_add4 N hs hB0 h11) N) (by positivity)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * s =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          rw [h8]
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        norm_cast

end ExplicitBounds2.Curves
