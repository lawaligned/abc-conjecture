import Arithmetic.Roth.MulLogAdd
import Arithmetic.ExplicitBounds.RothTheorem.OneDivMulCoefficientNorm

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2 MvPolynomial

theorem log_mul_add_one {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L) :
    Real.log ((d : ℝ) * L * (L + 1) ^ d) ≤ 2 * d * (1 + Real.log L) := by
  have h6 : (0 : ℝ) < d := by exact_mod_cast hd
  have h8 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h18 : 0 < L := by linarith
  have h19 : 0 < L + 1 := by linarith
  have h9 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h20 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos h6
  have h22 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have h24 : Real.log (L + 1) ≤ 1 + Real.log L := by
    have h2 : L + 1 ≤ 2 * L := by linarith
    have := Real.log_le_log h19 h2
    rw [Real.log_mul two_ne_zero h18.ne'] at this
    linarith
  rw [Real.log_mul (mul_pos h6 h18).ne' (pow_ne_zero _ h19.ne'),
    Real.log_mul h6.ne' h18.ne', Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left h24 h6.le, mul_le_mul_of_nonneg_right h8 h9]

theorem zero_lt_and_le_and_isCoprime_and (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ x' y' : ℤ, 0 < y' ∧ y' ≤ y ∧ IsCoprime x' y' ∧ (x : ℝ) / y = x' / y' := by
  obtain ⟨g, x', y', hg0, x2, hx, hy'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right x
      hy.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have h10 : 0 < y' := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨x', y', h10, ?_, Int.isCoprime_iff_gcd_eq_one.mpr x2, ?_⟩
  · nlinarith
  · have h18 : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hyR : (y' : ℝ) ≠ 0 := by     exact_mod_cast h10.ne'
    rw [hx, hy']
    push_cast
    field_simp

theorem pow_le2 {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e ≤ Real.log B) :
    y ^ e ≤ B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_le_exp.mpr h

theorem pow_lt {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem polynomialNat_one_div_add {d t : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (h18 : 3 ≤ d → ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → IsCoprime x y → |α - x / y| ≤ 1 →
        C * (1 + Real.log (coefficientNorm f)) ≤ Real.log y →
        (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) < |α - x /
            y|) :
    PolynomialNatDegreeEq d (1 / ((t : ℝ) + 1)) (((d : ℝ) + 4) * (C + 8 * ((d : ℝ) + 2) * ((t : ℝ) + 1))) := by
  intro f hfd hirr α hα x y hy x3
  have h11 : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hF0 : evalDefMvPolynomial (NSAbsLeCoefficient.sumMemSupportCoeffMul d f) x y ≠ 0 :=
      NSAbsLeCoefficient.evalDef_sumMem_ne_zero hfd hd hirr x y hy.ne'
  have h14 : 1 ≤ coefficientNorm f := by
    rw [← NSAbsLeCoefficient.sumMem_eq_coefficientNorm d f]
    apply NSAbsLeCoefficient.one_le6
    intro h
    apply hF0
    rw [h]
    simp [evalDefMvPolynomial]
  have h9 : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg h14
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set x4 := 1 + Real.log (coefficientNorm f) with x5
  have h19 : 1 ≤ x4 := by linarith
  set T : ℝ := (t : ℝ) + 1 with hT
  have h15 : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  set e : ℝ := 1 / T with he
  have he0 : 0 < e := by positivity
  have h20 : e * T = 1 := by
    rw [he]
    field_simp
  have h22 : 0 ≤ C * x4 := mul_nonneg hC (by linarith)
  have h24 : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * x4 ≤ Real.log y := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 4) h22]
  have h25 : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * x4 ≤ e * Real.log y := by
    have := mul_le_mul_of_nonneg_left h24 he0.le
    calc 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * x4
        = e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * x4) := by
          rw [show e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * x4) =
            8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * x4 * (e * T) by ring, h20, mul_one]
      _ ≤ e * Real.log y := this
  have h26 : 0 ≤ Real.log y := Real.log_nonneg hy1
  by_cases h1 : 1 < |α - x / y|
  · exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) h1
  push_neg at h1
  have h16 : 0 < (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d := by
    have : (0 : ℝ) < coefficientNorm f + 1 := by linarith
    have : (0 : ℝ) < coefficientNorm f := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have h27 : Real.log ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) ≤ 2 * d * x4 :=
    log_mul_add_one (by omega) h14
  obtain ⟨x', y', h10, h28, x2, heq⟩ := zero_lt_and_le_and_isCoprime_and x hy
  have h29 : (0 : ℝ) < y' := by exact_mod_cast h10
  have h30 : (1 : ℝ) ≤ y' := by exact_mod_cast h10
  have h33 : Real.log y' ≤ Real.log y := Real.log_le_log h29 (by exact_mod_cast h28)
  have h34 : 0 ≤ Real.log y' := Real.log_nonneg h30
  rw [heq] at h1 ⊢
  by_cases h35 : 3 ≤ d ∧ C * x4 ≤ Real.log y'
  · have hR := h18 h35.1 f hfd hirr α hα x' y' h10 x2 h1 h35.2
    refine lt_of_le_of_lt ?_ hR
    have h36 : 0 < (y' : ℝ) ^ (-(2 + 11 / (12 * T))) / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) := by
      positivity
    apply pow_le2 h11 h36
    rw [Real.log_div (Real.rpow_pos_of_pos h29 _).ne' h16.ne', Real.log_rpow h29]
    have h37 : 11 / (12 * T) = 11 / 12 * e := by
      rw [he]
      field_simp
    rw [h37]
    have hK' : Real.log ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) ≤ e * Real.log y / 12 := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 3 * d + 8) (by linarith : (0 :
          ℝ) ≤ x4)]
    linarith [mul_le_mul_of_nonneg_left h33 (by positivity : (0 : ℝ) ≤ 2 + 11 / 12 * e)]
  · have hL := one_div_mul_coefficientNorm hfd hd hirr hα h10 h1
    refine lt_of_lt_of_le ?_ hL
    have h36 : 0 < 1 / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * (y' : ℝ) ^ d) := by positivity
    apply pow_lt h11 h36
    rw [one_div, Real.log_inv, Real.log_mul h16.ne' (pow_pos h29 d).ne', Real.log_pow]
    by_cases h17 : 3 ≤ d
    · have hlt : Real.log y' < C * x4 := by
        by_contra hc
        exact h35 ⟨h17, not_lt.mp hc⟩
      have h38 : (0 : ℝ) < d := by linarith
      have hA : (d : ℝ) * Real.log y' < d * (C * x4) := mul_lt_mul_of_pos_left hlt h38
      have hB : (d : ℝ) * (C * x4) + 2 * d * x4 ≤ 2 * Real.log y := by
        have hP : 0 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T - 2 * d := by
          have h39 : 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * 1 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T
              :=
            mul_le_mul_of_nonneg_left h15 (by positivity)
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 14) (sq_nonneg (d : ℝ))]
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 8) h22,
          mul_nonneg hP (by linarith : (0 : ℝ) ≤ x4)]
      have h40 : 0 ≤ e * Real.log y := mul_nonneg he0.le h26
      linarith
    · have h41 : d = 2 := by omega
      subst h41
      have hA : (((2 : ℕ) : ℝ))   * Real.log y' ≤ 2 * Real.log y := by
        push_cast
        linarith
      push_cast at h25 h27 hA ⊢
      linarith

theorem pow_sub_add_div {adm : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hC : LeImpLeImpOne adm C)
    {d t : ℕ} (hK : adm (mulLogAdd d t) d (2 + 5 / (6 * ((t : ℝ) + 1))))
    (hd : 3 ≤ d) {f : Polynomial ℤ} (hfd : f.natDegree = d) (hirr : Irreducible (f.map
        (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) (h1 : |α -
        x / y| ≤ 1)
    (hY : (C (mulLogAdd d t) d (mulAddDefImpEq t) : ℝ) * (1 + Real.log (coefficientNorm f)) ≤ Real.log y) :
    (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) < |α - x / y|
        := by
  have h11 : (0 : ℝ) < y := by exact_mod_cast hy
  have h18 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have h17 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h19 : 1 / (((mulAddDefImpEq t : ℕ) : ℝ) + 1) = 1 / (12 * ((t : ℝ) + 1)) := by
    rw [show ((mulAddDefImpEq t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold mulAddDefImpEq; push_cast; ring]
  have h20 : 1 / (12 * ((t : ℝ) + 1)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h22 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h24 : 1 / (((mulAddDefImpEq t : ℕ) : ℝ) + 1) ≤ (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) := by
    rw [h19]
    linarith
  have hsum : (2 + 5 / (6 * ((t : ℝ) + 1))) + 1 / (((mulAddDefImpEq t : ℕ) : ℝ) + 1) =
      2 + 11 / (12 * ((t : ℝ) + 1)) := by
    rw [h19]
    field_simp
    ring
  have hn : 2 ≤ mulLogAdd d t := by
    unfold mulLogAdd
    omega
  have hF0 : evalDefMvPolynomial (NSAbsLeCoefficient.sumMemSupportCoeffMul d f) x y ≠ 0 :=
      NSAbsLeCoefficient.evalDef_sumMem_ne_zero hfd (by omega) hirr x y
      hy.ne'
  have h14 : 1 ≤ coefficientNorm f := by
    rw [← NSAbsLeCoefficient.sumMem_eq_coefficientNorm d f]
    apply NSAbsLeCoefficient.one_le6
    intro h
    apply hF0
    rw [h]
    simp [evalDefMvPolynomial]
  have hM : (y : ℝ) ≤ maxAbsDef x y := by
    unfold maxAbsDef
    rw [abs_of_pos h11]
    exact le_max_right _ _
  have hMp : 0 < maxAbsDef x y := lt_of_lt_of_le h11 hM
  have h25 : (C (mulLogAdd d t) d (mulAddDefImpEq t) : ℝ) * (1 + Real.log (fn205 (NSAbsLeCoefficient.sumMemSupportCoeffMul
      d f))) ≤
      Real.log (maxAbsDef x y) := by
    rw [NSAbsLeCoefficient.sumMem_eq_coefficientNorm]
    exact hY.trans (Real.log_le_log h11 hM)
  have h26 := hC (mulLogAdd d t) d (mulAddDefImpEq t) hn hd _ hK h24 (NSAbsLeCoefficient.sumMemSupportCoeffMul d f)
    ⟨NSAbsLeCoefficient.sumMem_isHomogeneous5 hfd.le,
        NSAbsLeCoefficient.squarefree_map_castRingHom_sumMem hfd hirr⟩ x y hxy hF0 h25
  set E : ℝ := (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 1 / (((mulAddDefImpEq t : ℕ) : ℝ) + 1) with h27
  have h28 : 0 ≤ E := by
    rw [h27]
    linarith
  have h29 : (0 : ℝ) < |((evalDefMvPolynomial (NSAbsLeCoefficient.sumMemSupportCoeffMul d f) x y : ℤ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hF0
  have h30 : maxAbsDef x y ^ E < |((evalDefMvPolynomial (NSAbsLeCoefficient.sumMemSupportCoeffMul d f) x y : ℤ) : ℝ)| := by
    rw [Real.rpow_def_of_pos hMp, ← Real.exp_log h29]
    apply Real.exp_lt_exp.mpr
    linarith [h26]
  have h33 : (y : ℝ) ^ E < |((evalDefMvPolynomial (NSAbsLeCoefficient.sumMemSupportCoeffMul d f) x y : ℤ) : ℝ)| :=
    lt_of_le_of_lt (Real.rpow_le_rpow h11.le hM h28) h30
  have h34 := aux314 hfd (by omega) hirr hα hy h1
  have hsplit : (y : ℝ) ^ E = (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h11, ← hsum, h27]
    congr 1
    ring
  have h6 : (0 : ℝ) < d := by linarith
  have h16 : 0 < (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d := by
    have : (0 : ℝ) < coefficientNorm f + 1 := by linarith
    have : (0 : ℝ) < coefficientNorm f := by linarith
    positivity
  rw [div_lt_iff₀ h16]
  have h35 : (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 11 / (12 * ((t : ℝ) + 1)))) <
      (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := by
    rw [← hsplit]
    exact lt_of_lt_of_le h33 h34
  have := lt_of_mul_lt_mul_left h35 (pow_nonneg h11.le d)
  linarith


theorem leAnd_mulLog_add_div {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : LeAndMul (mulLogAdd d t) d (2 + 5 / (6 * ((t : ℝ) +
    1))) := by
  unfold LeAndMul
  have h15 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have h18 : (t : ℝ) + 1 ≠ 0 := by linarith
  have h19 : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have h20 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at h19 h20 ⊢
  have h22 : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have h24 : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have h25 : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have h26 : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [h26, le_div_iff₀ (by positivity)]
    nlinarith
  have h27 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h28 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h29 : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have h30 : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) :=
          pow_le_pow_left₀ h24 h27 _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [h29]; linarith)
      _ ≤ 1 / 2 := h28
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : mulLogAdd d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold mulLogAdd
    ring
  have hpn : (1 - x) ^ mulLogAdd d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ mulLogAdd d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one h24 (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg h24 _) h30 _
  have h8 : (d : ℝ) * (1 - x) ^ mulLogAdd d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ mulLogAdd d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ mulLogAdd d t * (1 - x) ^ mulLogAdd d t)
      = ((2 + δ) ^ 2) ^ mulLogAdd d t * ((d : ℝ) * (1 - x) ^ mulLogAdd d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ mulLogAdd d t * 1 := mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = ((2 + δ) ^ 2) ^ mulLogAdd d t := mul_one _

theorem impLe : ImpLeImpImp := by
  intro C hC d t hd
  have h := polynomialNat_one_div_add (t := t) hd (C := (C (mulLogAdd d t) d (mulAddDefImpEq t) : ℝ)) (Nat.cast_nonneg
      _)
    (fun h17 _ hfd hirr _ hα _ _ hy hxy h1 hY =>
      pow_sub_add_div (adm := LeAndMul) hC (leAnd_mulLog_add_div (by omega) t) h17 hfd hirr hα hy hxy h1 hY)
  unfold addMulMulLog
  push_cast
  exact h

end ExplicitBounds2.RothTheorem2
