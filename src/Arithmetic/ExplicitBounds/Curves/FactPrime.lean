import Arithmetic.ExplicitBounds.Curves.EvalSumEqEqZero
import Arithmetic.ExplicitBounds.Curves.IsHomogeneousMul
import Arithmetic.ExplicitBounds.Curves.CoeffNeAddMulPow

noncomputable section

namespace ExplicitBounds2.Curves

open NumberField Polynomial Module CoreLib Arithmetic2 Arithmetic2.D CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

private theorem mul_sub_one_mul {a N : ℕ} (hN : 1 ≤ N) :
    a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

private theorem add_mul_sub_one {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤
    mulAddDef p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (mulAddDef p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + mulAddDef p a N := by
  zify [hN, hD]
  simp only [mulAddDef]
  push_cast
  ring

private theorem mul_sub_one_mul_sub_one_add {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N)
    (hD : (a + 1) * p ≤ mulAddDef p a N) (h2 : 2 * p ≤ p * (a * N * (N - 1)) +
        mulAddDef p a N) :
    p * (a * (N - 1) * (N - 1)) + (mulAddDef p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + mulAddDef p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [mulAddDef]
  push_cast
  ring

theorem factPrime145 : Curves.FactPrimeFieldIsAlgClosedCharP := by
  intro p _ K _ _ _ a N fn299 C0 b hL _ hA q qs x2 R R' h6 h8 hq hqs hqt
  obtain ⟨α, β, lam, x3⟩ := hL.existsLamMvPolynomial
  have h9 := x3.covec
  obtain ⟨x4, hN2, hmonic, x5, hwG, -, -, h10, hwb, x6, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, x7, hmono, hdt, x8, x9, x10, -⟩ := Curves.fieldCoeff K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have h11 : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h14 : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have h15 : (a + 1) * p ≤ mulAddDef p a N :=
      by simp only [mulAddDef]; nlinarith
  have h16 : 2 * p ≤ mulAddDef p a N := by simp only [mulAddDef]; nlinarith
  have h17 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h18 := add_mul_sub_one hN1 h15
  have h19 : 2 * p ≤ p * (a * N * (N - 1)) + mulAddDef p a N := by omega
  have h20 := mul_sub_one_mul_sub_one_add hN1 h11 h15 h19
  have h22 := mul_sub_one_mul (a := a) hN1
  simp only [sumEqMulAddAdd]
  unfold CoeffNeMulSub at h8
  generalize h24 : fn299.map (MvPolynomial.map (field10 (p := p) (K := K))) = x11 at *
  generalize hG : Curves.aevalOne x11 = G at *
  generalize hc : aevalOneDef C0 = c at *
  generalize hΔ : aevalOneDefEqMap (eq52 x11 (derivative x11)) = Δ at *
  generalize hD : mulAddDef p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize h25 : a * (N - 1) * (N - 1) = mulSubEq at *
  generalize hk : addMulSub p N = k at *
  have h26 : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans h17 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have h27 : ∀ {n m : ℤ} {u : K[X][X]}, n = m → CoeffNeZero a n u → CoeffNeZero a m u :=
      fun h hu => h ▸ hu
  have weight_add_le : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → CoeffNeZero a n u → CoeffNeZero a m u :=
    fun h hu => hmono _ _ _ h hu
  have h28 : ∀ {n m : ℕ} {u v : K[X][X]}, CoeffNeZero a n u → CoeffNeZero a m v →
      CoeffNeZero a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu fn94 => h27 (by push_cast; ring) (hmul _ _ _ _ hu fn94)
  have h29 : ∀ {n : ℕ} {u v : K[X][X]}, CoeffNeZero a n u → CoeffNeZero a n v → CoeffNeZero a n (u - v) :=
    fun hu fn94 => (x7 _ _ _ hu fn94).2
  have c3 : CoeffNeZero a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have h30 : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), CoeffNeZero a n u → CoeffNeZero a ((m * n : ℕ) : ℤ) (u ^
      m) := by
    intro n u m hu
    induction m with
    | zero => simpa using c3
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact h28 ih hu
  have c4 : CoeffNeZero a ((D - (a + 1) * p : ℕ) : ℤ) qs :=
    h27 (by push_cast [Nat.cast_sub h15]; ring) hqs
  have c5 : CoeffNeZero a ((D - 2 * p : ℕ) : ℤ) x2 := h27
      (by push_cast [Nat.cast_sub h16]; ring) hqt
  have c6 : CoeffNeZero a (mulSubEq : ℕ) b := h27 (by rw [← h25]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have c7 : CoeffNeZero a ((p * (a * N) : ℕ) : ℤ) c := h27 (by push_cast; ring) hwc
  have c8 : CoeffNeZero a ((a * N : ℕ) : ℤ) G := h27 (by push_cast; ring) hwG
  have c9 : CoeffNeZero a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    h27 (by push_cast [Nat.cast_sub h14]; ring) (x8 _ _ c8)
  have c10 : CoeffNeZero a ((a * N - 1 : ℕ) : ℤ) (sumEqGtMonomialDerivative G) :=
    h27 (by push_cast [Nat.cast_sub h11]; ring) (hdt _ _ c8)
  have h33 : Δ ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at h10
    omega
  have c11 : CoeffNeZero a (δ : ℕ) (C Δ) := by
    have h' := (x10 ((0 : ℕ) : ℤ) Δ 1 h33).2 c3
    rw [mul_one, h10] at h'
    exact h27 (by simp) h'
  have c12 : CoeffNeZero a ((p * δ + D : ℕ) : ℤ) R := by
    refine weight_add_le ?_ h8.1
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  have c13 : CoeffNeZero a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine weight_add_le ?_ h8.2
    push_cast [Nat.cast_sub h19]
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  obtain ⟨hb1, h34⟩ := x6
  have c14 : CoeffNeZero a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : CoeffNeZero a (δ : ℕ) (C Δ - b * derivative G) :=
      h29 c11 (h27 (by rw [h22]) (h28 c6 c9))
    have h' := (x9 N _ G _ hmonic x5 hwG hnum).2
    rw [h34, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h27 (by push_cast [Nat.cast_sub h17]; ring) h'
  obtain ⟨h1, h35⟩ := h6.1
  have c15 : CoeffNeZero a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : CoeffNeZero a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact h28 (h30 p c11) hq
    have t2 : CoeffNeZero a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      weight_add_le (by rw [← h18]; push_cast; linarith) (h28 (h28 (h30 p c6) c7) c4)
    have h' := (x9 N _ G _ hmonic x5 hwG (h29 (h29 t1 t2) c12)).2
    rw [h35, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h27 (by push_cast [Nat.cast_sub (le_trans h26 (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, h36⟩ := h6.2
  have c16 : CoeffNeZero a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : CoeffNeZero a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * x2) := by
      rw [C_pow]
      exact h27 (by congr 1; omega) (h28 (h30 p c11) c5)
    have t2 : CoeffNeZero a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * sumEqGtMonomialDerivative G ^ p * qs) :=
      h27 (by rw [← h20]; push_cast; ring) (h28 (h28 (h30 p c6) (h30 p c10)) c4)
    have h' := (x9 N _ G _ hmonic x5 hwG (h29 (h29 t1 t2) c13)).2
    rw [h36, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h27 (by push_cast [Nat.cast_sub h26]; ring) h'
  have hCF : CoeffIsHomogeneousSub a (a * N) x11 := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [h9.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact h9.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [h9.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have h37 := hCF.derivative2
  have h38 : (eq52 x11 (derivative x11)).IsHomogeneous δ := by
    have h' := isHomogeneous_mul h9 h37.1 h37.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [h14, hN1]; ring] at h'
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (fn146 K (fn53 x11)) =
        ξ (0, 0) ^ (a * N) * evalDefEq G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (fn146 K (MvPolynomial.pderiv 1 (fn53 x11))) =
        ξ (0, 0) ^ (a * N - a) *
          evalDefEq (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (fn146 K (MvPolynomial.pderiv 2 (fn53 x11))) =
        ξ (0, 0) ^ (a * N - 1) * evalDefEq (sumEqGtMonomialDerivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)
            ∧
      MvPolynomial.eval ξ (fn146 K C0) =
        ξ (0, 0) ^ (p * (a * N)) * evalDefEq c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (fn146 K (MvPolynomial.rename ![(0 : Fin 3), 2] (eq52 x11 (derivative
          x11)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_eq_zero_pow_mul_evalDef_aevalOne hCF ξ hx, hG]
    · rw [pderiv_one_fin_eq_derivative, eval_eq_zero_pow_mul_evalDef_aevalOne h37 ξ hx, aevalOne_derivative_eq_derivative, hG]
    · rw [pderiv_fin_eq_varWt, eval_eq_zero_pow_mul_evalDef_aevalOne hCF.coeffIs_sub_one_varWt ξ hx, aevalOne_varWt_one_eq_sumEq_aevalOne, hG]
    · rw [eval_eq_zero_pow hL.isWeightedHomogeneous ξ hx, hc]
    · rw [eval_rename_zero_fin h38 ξ hx, hΔ]
  have h39 := hL.eval₂MapEqGt2
  rw [map_eq_map7, h24] at h39
  have h40 := zero_pow_mul_sum C0 (isWeightedHomogeneous_oneDef hCF)
  rw [← h39] at h40
  set x12 := (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (eqGtEqZeroEq p K)
      (fn53 fn299)).coeff 1
  set h41 := fn146 K (MvPolynomial.rename ![(0 : Fin 3), 2] (eq52 x11 (derivative x11)))
  set x13 := fn146 K (fn53 x11)
  set x14 := fn146 K (MvPolynomial.pderiv 1 (fn53 x11))
  set x15 := fn146 K (MvPolynomial.pderiv 2 (fn53 x11))
  set x0 : mvPolynomialFinDefEqGtCommRing K := MvPolynomial.X ((0 : Fin 3), (0 : Fin 2))
  have h42 : h41 - sumEqGtSumEq a mulSubEq b * x14 = x13 * sumEqGtSumEq a (δ - a * N) hb1 := by
    refine eq116 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, x16, -, -, h43⟩ := ev ξ hx
    have h44 := congrArg (fun u => evalDefEq u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h34
    simp only [evalDef_sub_eq_evalDef, evalDef_mul_eq_evalDef, eq238] at h44
    rw [map_sub, map_mul, map_mul, h43, x16, e0, eval_sumEq_eq_zero c6 ξ hx, eval_sumEq_eq_zero c14 ξ hx]
    set x := ξ (0, 0)
    have h45 : x ^ mulSubEq * x ^ (a * N - a) = x ^ δ := by rw [← pow_add, h22]
    have h46 : x ^ (a * N) * x ^ (δ - a * N) = x ^ δ := by rw [← pow_add, Nat.add_sub_cancel' h17]
    linear_combination x ^ δ * h44 - (evalDefEq b _ _ * evalDefEq (derivative G) _ _) * h45 -
      (evalDefEq G _ _ * evalDefEq hb1 _ _) * h46
  have hB1 : h41 ^ p * sumEqGtSumEq a D q - x0 ^ p * sumEqGtSumEq a mulSubEq b ^ p * sumEqGtSumEq a (D - (a
      + 1) * p) qs *
      fn146 K C0 - sumEqGtSumEq a (p * δ + D) R = x13 * sumEqGtSumEq a (p * δ + D - a * N) h1 :=
          by
    refine eq116 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, -, h47, h43⟩ := ev ξ hx
    have h44 := congrArg (fun u => evalDefEq u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h35
    simp only [evalDef_sub_eq_evalDef, evalDef_mul_eq_evalDef, evalDef_pow_eq_evalDef, eq238, Polynomial.eval_pow] at h44
    simp only [x0, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [h43, e0, h47, eval_sumEq_eq_zero hq ξ hx, eval_sumEq_eq_zero c6 ξ hx, eval_sumEq_eq_zero c4 ξ hx,
      eval_sumEq_eq_zero c12 ξ hx, eval_sumEq_eq_zero c15 ξ hx]
    set x := ξ (0, 0)
    have h45 : (x ^ δ) ^ p * x ^ D = x ^ (p * δ + D) := by rw [← pow_mul, ← pow_add, mul_comm δ p]
    have h46 : x ^ p * (x ^ mulSubEq) ^ p * x ^ (D - (a + 1) * p) * x ^ (p * (a * N)) =
        x ^ (p * δ + D) := by
      rw [← h18]
      ring
    have h48 : x ^ (a * N) * x ^ (p * δ + D - a * N) = x ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D) * h44 + (Δ.eval _ ^ p * evalDefEq q _ _) * h45 -
      (evalDefEq b _ _ ^ p * evalDefEq qs _ _ * evalDefEq c _ _) * h46 - (evalDefEq G _ _ * evalDefEq h1 _ _) *
          h48
  have x17 : h41 ^ p * sumEqGtSumEq a (D - 2 * p) x2 - sumEqGtSumEq a mulSubEq b ^ p * sumEqGtSumEq a (D -
      (a + 1) * p) qs *
      x15 ^ p - sumEqGtSumEq a (p * δ + D - 2 * p) R' = x13 * sumEqGtSumEq a (p * δ + D - 2 * p - a *
          N) h2 := by
    refine eq116 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, h49, -, h43⟩ := ev ξ hx
    have h44 := congrArg (fun u => evalDefEq u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h36
    simp only [evalDef_sub_eq_evalDef, evalDef_mul_eq_evalDef, evalDef_pow_eq_evalDef, eq238, Polynomial.eval_pow] at h44
    simp only [map_sub, map_mul, map_pow]
    rw [h43, e0, h49, eval_sumEq_eq_zero c5 ξ hx, eval_sumEq_eq_zero c6 ξ hx, eval_sumEq_eq_zero c4 ξ hx,
      eval_sumEq_eq_zero c13 ξ hx, eval_sumEq_eq_zero c16 ξ hx]
    set x := ξ (0, 0)
    have h45 : (x ^ δ) ^ p * x ^ (D - 2 * p) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have h46 : (x ^ mulSubEq) ^ p * x ^ (D - (a + 1) * p) * (x ^ (a * N - 1)) ^ p =
        x ^ (p * δ + D - 2 * p) := by
      rw [← h20]
      ring
    have h48 : x ^ (a * N) * x ^ (p * δ + D - 2 * p - a * N) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D - 2 * p) * h44 + (Δ.eval _ ^ p * evalDefEq x2 _ _) * h45 -
      (evalDefEq b _ _ ^ p * evalDefEq qs _ _ * evalDefEq (sumEqGtMonomialDerivative G) _ _ ^ p) * h46 - (evalDefEq G _ _ *
          evalDefEq h2 _ _) * h48
  have h50 : h41 ^ p = sumEqGtSumEq a mulSubEq b ^ p * x14 ^ p + x13 ^ p * sumEqGtSumEq a (δ - a * N) hb1 ^
      p := by
    rw [show h41 = sumEqGtSumEq a mulSubEq b * x14 + x13 * sumEqGtSumEq a (δ - a * N) hb1
        by linear_combination h42,
      add_pow_char, mul_pow, mul_pow]
  have key : h41 ^ p * (sumEqGtSumEq a D q + sumEqGtSumEq a (D - (a + 1) * p) qs * zeroPowMulOneSub p a +
        sumEqGtSumEq a (D - 2 * p) x2 * zeroPowMul p) =
      sumEqGtSumEq a (p * δ + D) R + sumEqGtSumEq a (p * δ + D - 2 * p) R' * zeroPowMul p +
        x13 * (sumEqGtSumEq a (p * δ + D - a * N) h1 + sumEqGtSumEq a (p * δ + D - 2 * p - a * N) h2
            * zeroPowMul p) +
        x13 ^ p * (sumEqGtSumEq a (δ - a * N) hb1 ^ p * sumEqGtSumEq a (D - (a + 1) * p) qs *
            zeroPowMulOneSub p a -
          ((a * N : ℕ) : mvPolynomialFinDefEqGtCommRing K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) *
            sumEqGtSumEq a mulSubEq b ^ p * sumEqGtSumEq a (D - (a + 1) * p) qs) +
        x12 * (x0 ^ p * sumEqGtSumEq a mulSubEq b ^ p * sumEqGtSumEq a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + zeroPowMul p * x17 + (sumEqGtSumEq a (D - (a + 1) * p) qs * zeroPowMulOneSub p
        a) * h50 -
      (sumEqGtSumEq a mulSubEq b ^ p * sumEqGtSumEq a (D - (a + 1) * p) qs) * h40
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : mvPolynomialFinDefEqGtCommRing K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (eqZeroOneMulOne a
        p) m →
        φ.IsWeightedHomogeneous (eqZeroOneMulOne a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : mvPolynomialFinDefEqGtCommRing K) ^ n).IsWeightedHomogeneous (eqZeroOneMulOne a p) (n *
            eqZeroOneMulOne a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (eqZeroOneMulOne a p) v).pow n
    have hX1 : ∀ v : Fin 3 × Fin 2,
        (MvPolynomial.X v : mvPolynomialFinDefEqGtCommRing K).IsWeightedHomogeneous (eqZeroOneMulOne a p)
            (eqZeroOneMulOne a p v) :=
      MvPolynomial.isWeightedHomogeneous_X K (eqZeroOneMulOne a p)
    have h51 : (MvPolynomial.C (a : K) : mvPolynomialFinDefEqGtCommRing K) = (a : mvPolynomialFinDefEqGtCommRing K) := map_natCast _ _
    have hS1 : (zeroPowMulOneSub p a : mvPolynomialFinDefEqGtCommRing K).IsWeightedHomogeneous (eqZeroOneMulOne a p) (p + p *
        a) := by
      rw [zeroPowMulOneSub, ← h51]
      exact (wt (by simp [eqZeroOneMulOne, oneDefEqZero]) ((hX (0, 0) p).mul (hX1 (1, 1)))).sub
        (wt (by simp [eqZeroOneMulOne, oneDefEqZero]; ring)
          (((MvPolynomial.isWeightedHomogeneous_C (eqZeroOneMulOne a p) (a : K)).mul
            (hX (1, 0) p)).mul (hX1 (0, 1))))
    have h52 : (zeroPowMul p : mvPolynomialFinDefEqGtCommRing K).IsWeightedHomogeneous (eqZeroOneMulOne a p) (2 * p) :=
        by
      rw [zeroPowMul]
      exact (wt
          (by simp [eqZeroOneMulOne, oneDefEqZero]; ring) ((hX (0, 0) p).mul (hX1 (2, 1)))).sub
        (wt (by simp [eqZeroOneMulOne, oneDefEqZero]; ring) ((hX (2, 0) p).mul (hX1 (0, 1))))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((sumEq_isWeightedHomogeneous_eqZero p c4).mul hS1)
    have x18 := wt (n := D) (by omega) ((sumEq_isWeightedHomogeneous_eqZero p c5).mul h52)
    exact ((sumEq_isWeightedHomogeneous_eqZero p hq).add e2).add x18
  ·
    obtain ⟨A1, hA1⟩ := zero_fin_zero_fin h8.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := zero_fin_zero_fin h8.2 (D + k) (e := p * δ + D - 2 * p)
      (by push_cast [Nat.cast_sub h19]; linarith)
    rw [key, hA1, hA2]
    have m0 : x0 ^ (D + k) ∈ Ideal.span {x0 ^ (D + k), x13, x12} := Ideal.subset_span (by simp)
    have h53 : x13 ∈ Ideal.span {x0 ^ (D + k), x13, x12} := Ideal.subset_span (by simp)
    have h54 : x12 ∈ Ideal.span {x0 ^ (D + k), x13, x12} := Ideal.subset_span (by simp)
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h53))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h53 p hp1))) (Ideal.mul_mem_right _ _ h54)
  ·
    intro ξ x19 x20 hx _ x21 hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, x19, x20, mul_zero, zero_mul, add_zero,
      zero_pow (Nat.pos_iff_ne_zero.mp hp1)] at hk'
    rw [eval_sumEq_eq_zero c12 ξ hx, eval_sumEq_eq_zero c13 ξ hx] at hk'
    apply x21
    set x := ξ (0, 0)
    set t0 := ξ (2, 0) / x
    set s0 := ξ (1, 0) / x ^ a
    have field103 : x ^ (p * δ + D) = x ^ (p * δ + D - 2 * p) * x ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [field103] at hk'
    have h5 : x ^ (p * δ + D - 2 * p) *
        (x ^ (2 * p) * evalDefEq R t0 s0 + evalDefEq R' t0 s0 * MvPolynomial.eval ξ (zeroPowMul p)) =
            0 := by
      linear_combination -hk'
    have x22 := (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ hx)
    field_simp
    linear_combination x22

end ExplicitBounds2.Curves
