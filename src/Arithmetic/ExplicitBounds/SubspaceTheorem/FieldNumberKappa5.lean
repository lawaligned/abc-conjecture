import Arithmetic.ExplicitBounds.SubspaceTheorem.DiagonalEqGt
import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa5
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open _root_.NumberField Finset

private theorem log_le3 (m : ℕ) : Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 h : (0 : ℝ) < m)
    linarith

private theorem log_factorial_le_log (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
  rw [Real.log_pow] at h2
  calc Real.log (m.factorial : ℝ) ≤ m * Real.log m := h2
    _ ≤ m * m := mul_le_mul_of_nonneg_left (log_le3 m) (Nat.cast_nonneg _)
    _ = (m : ℝ) ^ 2 := by ring

private theorem mul_pow_add_pow (n R d : ℕ) :
    5 * d * n ^ 2 + d ^ 2 * n ^ 2 ≤ kappa34 n R d ∧ d * n ≤ kappa34 n R d ∧
      n ≤ kappa34 n R d ∧
      (d * d + d * R ^ n) * n ^ 2 + d * n ^ 2 ≤ kappa34 n R d ∧
      (d * d + d * R ^ n) * n ≤ kappa34 n R d := by
  set X := R ^ n with hX
  set Q := (n + 1) ^ 2 * (d + 1) ^ 2 * (X + d + 2) with hQ
  have hC : kappa34 n R d = 6 * Q := rfl
  have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn1 : n ≤ (n + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (n + 1))
  have h6 : d ≤ (d + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (d + 1))
  have h8 : d * (d + X + 1) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul h6 (by omega)
  have h9 : d * (d + X) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul h6 (by omega)
  have h10 : d * (d + 5) ≤ 6 * (d + 1) ^ 2 := by
    calc d * (d + 5) ≤ (d + 1) * (6 * (d + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (d + 1) ^ 2 := by ring
  have hd : d ≤ (d + 1) ^ 2 * (X + d + 2) :=
    le_trans h6 (Nat.le_mul_of_pos_right _ (by omega))
  have h11 : (n + 1) ^ 2 * (d + 1) ^ 2 ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 5 * d * n ^ 2 + d ^ 2 * n ^ 2 = (d * (d + 5)) * n ^ 2 := by ring
      _ ≤ (6 * (d + 1) ^ 2) * (n + 1) ^ 2 := Nat.mul_le_mul h10 hn2
      _ = 6 * ((n + 1) ^ 2 * (d + 1) ^ 2) := by ring
      _ ≤ 6 * Q := Nat.mul_le_mul_left _ h11
      _ = _ := hC.symm
  · calc d * n ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hd hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc n ≤ (n + 1) ^ 2 := hn1
      _ ≤ (n + 1) ^ 2 * ((d + 1) ^ 2 * (X + d + 2)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n ^ 2 + d * n ^ 2 = (d * (d + X + 1)) * n ^ 2 := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul h8 hn2
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n = (d * (d + X)) * n := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul h9 hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm

theorem fieldNumber_kappa34 (hP : MatrixFinImp) : FieldNumberFieldFinrank21 kappa34 := by
  intro n R d K _ _ hd L h₁ hL hh T x2 x3 hF a b x lam hS
  have h6 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    exact_mod_cast this
  have hs1 : 1 ≤ oneAddLogAbsDiscr K h₁ := by unfold oneAddLogAbsDiscr; linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hV : sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T x2 x3) a b = 0 := by simp [sumInfinitePlaceMultMulSum]
    rw [hV]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.log_one, mul_zero, add_zero,
      abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h8 : ∀ w, ((ImpImp4.eqInfEq L T x2 x3).inf w).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (x2 w i) j)).mp (hF.1 w))).ne_zero
  have isHomogeneousSubOne2 := zero_lt3 _ a b x lam hS h8
  have h9 : 0 < ∏ j, lam j := prod_pos fun j _ => isHomogeneousSubOne2 j
  have h10 : ∀ v : FinitePlace K, 0 < absNormAsIdealDef v := fun v => lt_trans one_pos (one_lt_absNorm2 v)
  have h11 : 0 < ∏ v ∈ T, ∏ i, absNormAsIdealDef v ^ a v i :=
    prod_pos fun v _ => prod_pos fun i _ => pow_pos (h10 v) _
  have h14 : Real.log (∏ v ∈ T, ∏ i, absNormAsIdealDef v ^ a v i) =
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (absNormAsIdealDef v) := by
    rw [Real.log_prod fun v _ => (prod_pos fun i _ => pow_pos (h10 v) _).ne']
    refine sum_congr rfl fun v _ => ?_
    rw [Real.log_prod fun i _ => (pow_pos (h10 v) _).ne']
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have hV : sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T x2 x3) a b =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
        Real.log (∏ v ∈ T, ∏ i, absNormAsIdealDef v ^ a v i) := by
    rw [h14]; rfl
  have h15 := prod_infinitePlace_inf_det (ImpImp4.eqInfEq L T x2 x3) a b x lam hS
  have h16 := one_le_factorial_mul L h₁ hL hh T x2 x3 hF
  rw [hd] at h15 h16
  have hF0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h17 : ∏ v ∈ T, ∏ i, absNormAsIdealDef v ^ a v i ≤
      ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
        ((n.factorial : ℝ) ^ d * Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
          (∏ j, lam j) ^ d) := by
    calc ∏ v ∈ T, ∏ i, absNormAsIdealDef v ^ a v i ≤
          (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((ImpImp4.eqInfEq L T x2 x3).inf w).det ^ w.mult) *
              ∏ v ∈ T, v ((ImpImp4.eqInfEq L T x2 x3).fin v).det)) *
            ∏ v ∈ T, ∏ i, absNormAsIdealDef v ^ a v i := le_mul_of_one_le_left h11.le h16
      _ = ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((ImpImp4.eqInfEq L T x2 x3).inf w).det ^ w.mult) *
              (∏ v ∈ T, v ((ImpImp4.eqInfEq L T x2 x3).fin v).det) *
              ∏ v ∈ T, ∏ i, absNormAsIdealDef v ^ a v i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h15
            (pow_nonneg (mul_nonneg hF0.le (Real.exp_pos _).le) _)
  have h18 := prod_div_mul_pow hP (ImpImp4.eqInfEq L T x2 x3) a b x lam hS h8
    (fun v _ i j => (hL _ _).1) (fun w i j => (hL _ _).2) hn
  rw [hd] at h18
  set P := ∏ j, lam j with x4
  set NT := ∏ v ∈ T, ∏ i, absNormAsIdealDef v ^ a v i with x5
  set finDefEqEq := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i with x6
  set x7 := Real.log |(discr K : ℝ)| with h19
  set F := (n.factorial : ℝ) with x8
  set x9 := F * Real.exp (n * h₁) with x10
  set c0 : ℝ := 2 * n * 2 ^ n with h20
  set x11 := ((d * n).factorial : ℝ) with h22
  set x12 := (2 * n * Real.exp h₁) ^ (d * n) with h24
  set ImpImp2 := Real.sqrt |(discr K : ℝ)| ^ n with h25
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h2n : (0 : ℝ) < 2 * n := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; linarith
  have hc0 : 0 < c0 := mul_pos h2n (pow_pos two_pos n)
  have hFa : 0 < x11 := by rw [h22]; exact_mod_cast Nat.factorial_pos _
  have h26 : 0 < x12 := pow_pos (mul_pos h2n (Real.exp_pos _)) _
  have hsq : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.2 (abs_pos.2
    (by exact_mod_cast NumberField.discr_ne_zero (K := K)))
  have h27 : 0 < ImpImp2 := pow_pos hsq n
  have h28 : 0 < x9 := mul_pos hF0 (Real.exp_pos _)
  have h29 : P ^ d / (c0 ^ n) ^ d ≤ Real.exp (-finDefEqEq) * (x11 * x12) * (NT * ImpImp2) := by
    have h := h18
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow] at h
    exact h
  have h30 : P ^ d ≤ (c0 ^ n) ^ d * (Real.exp (-finDefEqEq) * (x11 * x12) * (NT * ImpImp2)) := by
    rwa [div_le_iff₀ (pow_pos (pow_pos hc0 n) d), mul_comm] at h29
  have hR1 : 0 < Real.exp (-finDefEqEq) * (x11 * x12) := mul_pos (Real.exp_pos _) (mul_pos hFa h26)
  have h33 : 0 < NT * ImpImp2 := mul_pos h11 h27
  have h34 : Real.log ((c0 ^ n) ^ d * (Real.exp (-finDefEqEq) * (x11 * x12) * (NT * ImpImp2))) =
      Real.log ((c0 ^ n) ^ d) + -finDefEqEq + Real.log x11 + Real.log x12 + Real.log NT + Real.log ImpImp2 := by
    rw [Real.log_mul (pow_pos (pow_pos hc0 n) d).ne' (mul_pos hR1 h33).ne',
      Real.log_mul hR1.ne' h33.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos hFa h26).ne',
      Real.log_exp, Real.log_mul hFa.ne' h26.ne', Real.log_mul h11.ne' h27.ne']
    ring
  have h35 : Real.log ((c0 ^ n) ^ d) = ((n : ℝ) * d) * Real.log c0 := by
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have h36 : Real.log x12 = ((d : ℝ) * n) * (Real.log (2 * n) + h₁) := by
    rw [h24, Real.log_pow, Real.log_mul h2n.ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have h37 : Real.log ImpImp2 = n * (x7 / 2) := by
    rw [h25, Real.log_pow, Real.log_sqrt (abs_nonneg _)]
  have h38 := Real.log_le_log (pow_pos h9 d) h30
  rw [Real.log_pow, h34, h35, h36, h37] at h38
  have h39 : 0 < F ^ d * Real.exp finDefEqEq := mul_pos (pow_pos hF0 d) (Real.exp_pos _)
  have hL2 : 0 < F ^ d * Real.exp finDefEqEq * P ^ d := mul_pos h39 (pow_pos h9 d)
  have h40 := Real.log_le_log h11 h17
  rw [Real.log_mul (pow_pos h28 _).ne' hL2.ne', Real.log_pow, Real.log_mul h39.ne'
      (pow_pos h9 d).ne', Real.log_mul (pow_pos hF0 d).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_pow, x10, Real.log_mul hF0.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h40
  push_cast at h40
  have h41 : Real.log F ≤ (n : ℝ) ^ 2 := log_factorial_le_log n
  have h42 : Real.log x11 ≤ ((d : ℝ) * n) ^ 2 := by
    have := log_factorial_le_log (d * n)
    push_cast at this
    exact this
  have h43 : Real.log (2 * n) ≤ 2 * n := by
    have := log_le3 (2 * n)
    push_cast at this
    exact this
  have h44 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h45 : Real.log c0 ≤ 3 * n := by
    rw [h20, Real.log_mul h2n.ne' (pow_pos two_pos n).ne', Real.log_pow]
    have := mul_le_mul_of_nonneg_left h44 hnn
    linarith
  obtain ⟨field65, h46, qc, h47, h48⟩ := mul_pow_add_pow n R d
  set x13 : ℝ := (kappa34 n R d : ℝ) with h49
  have h50 : (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) ≤ x13 := by rw [h49]; exact_mod_cast field65
  have falseTrueLemma : ((d : ℝ) * n) ≤ x13 := by rw [h49]; exact_mod_cast h46
  have rc : (n : ℝ) ≤ x13 := by rw [h49]; exact_mod_cast qc
  have oneVarsVariable : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n ^ 2 + d * n ^ 2 : ℝ) ≤ x13 := by
    rw [h49]; exact_mod_cast h47
  have re : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n : ℝ) ≤ x13 := by rw [h49]; exact_mod_cast h48
  have h51 : 0 ≤ x13 := Nat.cast_nonneg _
  have hCs : x13 * (1 + h₁ + x7) = x13 + x13 * h₁ + x13 * x7 := by ring
  have h52 : 0 ≤ x13 * x7 := mul_nonneg h51 h6
  rw [hV]
  unfold oneAddLogAbsDiscr
  rw [← h19, abs_le]
  constructor
  ·
    set x14 : ℝ := (d : ℝ) * d + d * (R : ℝ) ^ n with x15
    have h53 : -(d * Real.log P + (finDefEqEq - Real.log NT)) ≤
        x14 * (Real.log F + n * h₁) + d * Real.log F := by linarith
    have h54 : x14 * (Real.log F + n * h₁) + d * Real.log F ≤
        (x14 * n ^ 2 + d * n ^ 2) + (x14 * n) * h₁ := by
      have e1 : x14 * Real.log F ≤ x14 * n ^ 2 := mul_le_mul_of_nonneg_left h41 (by positivity)
      have e2 : (d : ℝ) * Real.log F ≤ d * n ^ 2 := mul_le_mul_of_nonneg_left h41 hdn
      have h55 : x14 * (Real.log F + n * h₁) = x14 * Real.log F + (x14 * n) * h₁ := by ring
      linarith
    have h56 : (x14 * n ^ 2 + d * n ^ 2) + (x14 * n) * h₁ ≤ x13 + x13 * h₁ := by
      have h57 : (x14 * n) * h₁ ≤ x13 * h₁ := mul_le_mul_of_nonneg_right re hh
      linarith
    linarith
  ·
    have h53 : (d : ℝ) * Real.log P + (finDefEqEq - Real.log NT) ≤ ((n : ℝ) * d) * Real.log c0 +
        Real.log x11 + ((d : ℝ) * n) * (Real.log (2 * n) + h₁) + n * (x7 / 2) := by linarith
    have e1 : ((n : ℝ) * d) * Real.log c0 ≤ ((n : ℝ) * d) * (3 * n) :=
      mul_le_mul_of_nonneg_left h45 (mul_nonneg hnn hdn)
    have e2 : ((d : ℝ) * n) * (Real.log (2 * n) + h₁) ≤ ((d : ℝ) * n) * (2 * n + h₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hdn hnn)
    have h55 : ((n : ℝ) * d) * (3 * n) + ((d : ℝ) * n) ^ 2 + ((d : ℝ) * n) * (2 * n + h₁) =
        (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) + ((d : ℝ) * n) * h₁ := by ring
    have h57 : ((d : ℝ) * n) * h₁ ≤ x13 * h₁ := mul_le_mul_of_nonneg_right falseTrueLemma hh
    have h58 : (n : ℝ) * (x7 / 2) ≤ x13 * x7 := by
      have : (n : ℝ) * x7 ≤ x13 * x7 := mul_le_mul_of_nonneg_right rc h6
      have : (0 : ℝ) ≤ n * x7 := mul_nonneg hnn h6
      linarith
    linarith

end ExplicitBounds2.SubspaceTheorem2
