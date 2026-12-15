import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.EqGtDefClassicalValuationField

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open Polynomial NumberField IsDedekindDomain NS393.NSAddLePow

namespace ImpMatrixImpFieldNumber

section NSFieldNumber
variable {L : Type} [Field L] [NumberField L]

theorem mul_eq_add3 (w : HeightOneSpectrum (𝓞 L)) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    NSEq.subLogValuation w (y * z) = NSEq.subLogValuation w y + NSEq.subLogValuation w z := by
  unfold NSEq.subLogValuation
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

theorem zero_lt_subLog2 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : NSEq.LiesOver2 w q) :
    0 < NSEq.subLogValuation w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have h6 : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have h := (WithZero.log_lt_log h6 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold NSEq.subLogValuation
  omega

theorem divDef_mul_eq_one {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : NSEq.LiesOver2 w q) {y : L}
    (hy : y ≠ 0) :
    NSEq.divDefValuationLe w q ((q : L) * y) = 1 + NSEq.divDefValuationLe w q y := by
  have h8 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have h : (0 : ℝ) < NSEq.subLogValuation w (q : L) := by exact_mod_cast zero_lt_subLog2 hq
  unfold NSEq.divDefValuationLe
  rw [mul_eq_add3 w h8 hy]
  push_cast
  field_simp

theorem divDef_eq_zero2 {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    NSEq.divDefValuationLe w q y = 0 := by
  simp [NSEq.divDefValuationLe, NSEq.subLogValuation, h]

theorem maxZero_divDef_eq_zero {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h₀ : w.valuation L y = 1)
    (h₁ : w.valuation L (1 - y) = 1) : NSEq.maxZeroAdd (NSEq.divDefValuationLe w q) y = 0 :=
        by
  simp [NSEq.maxZeroAdd, divDef_eq_zero2 q h₀, divDef_eq_zero2 q h₁]

theorem valuation_eq_one2 {F : Type} [Field F] [NumberField F] (ψ : F →ₐ[ℚ] L)
    (P : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F}
    (hy : P.valuation F y = 1) : w.valuation L (ψ y) = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h₁ : 1 ≤ w.valuation L (ψ y) := not_lt.1 fun h => (hP y).2 h |>.ne hy
  have h₂ : 1 ≤ w.valuation L (ψ y⁻¹) :=
      not_lt.1 fun h => (hP y⁻¹).2 h |>.ne (by rw [map_inv₀, hy, inv_one])
  have h₃ : w.valuation L (ψ y) * w.valuation L (ψ y⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one, map_one]
  exact le_antisymm (h₃ ▸ le_mul_of_one_le_right' h₂) h₁

end NSFieldNumber

theorem zero_le_classicalValuation {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) :
    0 ≤ classicalValuationEq P q x₀ := by
  unfold classicalValuationEq
  split_ifs
  · have h : (1 : ℝ) / (NSEq.subLogValuation P (q : F) : ℝ) ≤ 1 := by
      rcases le_or_gt (NSEq.subLogValuation P (q : F)) 0 with h | h
      · exact (div_nonpos_of_nonneg_of_nonpos zero_le_one (by exact_mod_cast h)).trans zero_le_one
      · rw [div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    linarith
  · exact zero_le_one

section Padic
variable {q : ℕ} [Fact q.Prime]

theorem padicNorm_le_one {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero h]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
        (neg_nonpos.2 ht)

theorem padicNorm_mul_lt_one {t : ℚ} (ht : 0 ≤ padicValRat q t) :
    padicNorm q (q * t) < 1 := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  have h₁ := padicNorm_le_one (q := q) ht
  have h₂ : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  exact (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg q)) h₁).trans_lt h₂

end Padic

theorem sumEval_eq_gt_sum_mul_eq_sum {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) : sumEvalPderiv t (fun l => ∑ b, c b * v b l) f = ∑ b,
        c b * sumEvalPderiv t (v b) f := by
  unfold sumEvalPderiv
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem sumEval_smul_eq_mul {d : ℕ} (t u : Fin d → ℚ) (r : ℚ) (f : MvPolynomial (Fin d) ℚ) :
    sumEvalPderiv t (r • u) f = r * sumEvalPderiv t u f := by
  unfold sumEvalPderiv
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem sumEval_mul_eq_mul {d s : ℕ} {ι : Type} (t : Fin d → ℚ) (C' : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ)
    (f : MvPolynomial (Fin d) ℚ) (l : ι)
    (hl : ∀ b, V b l / x l = sumEvalPderiv t (v b) f) (a : Fin s) :
    sumEvalPderiv t ((C' * v) a) f = (C' * V) a l / x l := by
  have h : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  rw [h, sumEval_eq_gt_sum_mul_eq_sum]
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc, hl]

end ImpMatrixImpFieldNumber

open ImpMatrixImpFieldNumber in
theorem impMatrix2 : ImpMatrixImpFieldNumber := by
  intro x2 x3 h8 x4 x5 F L ι _ _ _ _ d s e x₀ v x V ψ P w q C hG hw x6 hP x7 hC hrows
  obtain ⟨hd, hx0, hx1, -, x8, hsym⟩ := hG
  rcases s with _ | n
  · simp [NSEq.divDefValuationLe, NSEq.subLogValuation]
  have : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨C', a₀, h9, ⟨c, hc, h10⟩, hint⟩ := x2 ι n q x V C hw.1 hrows
  have h11 : (eqGtDefClassicalValuationField x₀ ψ (C * v)).det = (eqGtDefClassicalValuationField x₀ ψ (C' * v)).det := by
    rw [h8, h8, h9]
  have h14 : (eqGtDefClassicalValuationField x₀ ψ (C' * v)).det ≠ 0 := by
    rw [h8, h9]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) x7
  have hsum : ∑ a, ∑ a', (if a = a₀ then classicalValuationEq (P a') q x₀ else 0) = ∑ a',
      classicalValuationEq (P a') q x₀ := by
    rw [Finset.sum_comm]
    simp
  rw [h11, Finset.sum_sub_distrib, ← hsum]
  refine x5 L w q (n + 1) _
      (fun a' => NSEq.maxZeroAdd (NSEq.divDefValuationLe w q) (ψ a' x₀))
    (fun a a' => if a = a₀ then classicalValuationEq (P a') q x₀ else 0) hw
    (fun a a' => by split_ifs; exacts [zero_le_classicalValuation _ _ _, le_rfl]) ?_ h14
  intro a a' h6
  simp only [eqGtDefClassicalValuationField, Matrix.of_apply] at h6 ⊢
  have h15 : NSAddLePow.fn75 x₀ ((C' * v) a) ≠ 0 := fun h => h6 (by rw [h, map_zero])
  have h16 : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  split_ifs with ha
  ·
    rw [← ha] at h10
    have h17 : NSAddLePow.fn75 x₀ (0 : Fin d → ℚ) = 0 := by simpa using x3 F d x₀ 1 0 0
    have h18 : NSAddLePow.fn75 x₀ ((q : ℚ) • (C' * v) a) = (q : F) * NSAddLePow.fn75 x₀ ((C' * v) a) := by
      simpa [h17] using x3 F d x₀ q ((C' * v) a) 0
    have hψ : ψ a' (NSAddLePow.fn75 x₀ ((q : ℚ) • (C' * v) a)) = (q : L) * ψ a' (NSAddLePow.fn75 x₀ ((C' *
        v) a)) := by
      rw [h18, map_mul, map_natCast]
    have h19 : NSAddLePow.fn75 x₀ ((q : ℚ) • (C' * v) a) ≠ 0 := by
      rw [h18]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hw.1.ne_zero) h15
    have h20 : NSEq.divDefValuationLe w q (ψ a' (NSAddLePow.fn75 x₀ ((q : ℚ) • (C' * v) a))) =
        1 + NSEq.divDefValuationLe w q (ψ a' (NSAddLePow.fn75 x₀ ((C' * v) a))) := by
      rw [hψ, divDef_mul_eq_one hw h6]
    obtain ⟨γ, hγ⟩ := x8 ((q : ℚ) • C' a)
    have hu : (fun l => ∑ b, ((q : ℚ) • C' a) b * v b l) = (q : ℚ) • (C' * v) a := by
      funext l
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [hu] at hγ
    have hcong : ∀ f ∈ addSubOne (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (NSEq.coeff2 d x₀) f ≠ 0 →
        padicNorm q (sumEvalPderiv (NSEq.coeff2 d x₀) ((q : ℚ) • (C' * v) a) f -
          (q * c) * padicValRat q (MvPolynomial.eval (NSEq.coeff2 d x₀) f)) < 1 := by
      intro f hf h0
      obtain ⟨l, hxl, hl⟩ := hsym f hf h0
      have hfac : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
      have fn94 : padicValRat q (x l) = padicValRat q (MvPolynomial.eval (NSEq.coeff2 d x₀)
          f) := by
        rw [hxl, padicValRat.mul (pow_ne_zero _ hfac) h0, padicValRat.pow, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd ((Nat.Prime.dvd_factorial hw.1).not.2 (by omega))]
        simp
      rw [sumEval_smul_eq_mul, sumEval_mul_eq_mul _ C' v x V f l hl, ← fn94]
      have h : (q : ℚ) * ((C' * V) a l / x l) - q * c * padicValRat q (x l) =
          q * ((C' * V) a l / x l - c * padicValRat q (x l)) := by ring
      rw [h]
      exact padicNorm_mul_lt_one (h10 l)
    have hint' : ∀ f ∈ addSubOne (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        padicNorm q (sumEvalPderiv (NSEq.coeff2 d x₀) ((q : ℚ) • (C' * v) a) f) ≤ 1 := by
      intro f hf
      by_cases h0 : MvPolynomial.eval (NSEq.coeff2 d x₀) f = 0
      · simp [sumEvalPderiv, h0]
      have hρ : padicNorm q ((q : ℚ) * c * padicValRat q
          (MvPolynomial.eval (NSEq.coeff2 d x₀) f)) ≤ 1 := by
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans
            (padicNorm_le_one hc)
      calc padicNorm q (sumEvalPderiv (NSEq.coeff2 d x₀) ((q : ℚ) • (C' * v) a) f)
          = padicNorm q ((sumEvalPderiv (NSEq.coeff2 d x₀) ((q : ℚ) • (C' * v) a) f -
              (q * c) * padicValRat q (MvPolynomial.eval (NSEq.coeff2 d x₀) f)) +
              (q * c) * padicValRat q (MvPolynomial.eval (NSEq.coeff2 d x₀) f)) := by
                rw [sub_add_cancel]
        _ ≤ _ := padicNorm.nonarchimedean
        _ ≤ 1 := max_le (hcong f hf h0).le hρ
    have h22 := x4 F L (ψ a') w q d x₀ ((q : ℚ) • (C' * v) a) γ hd hw hx0 hx1 hγ h19 hint'
    unfold classicalValuationEq
    split_ifs with hunit
    · have hw0 := valuation_eq_one2 (ψ a') (P a') w (hP a') hunit.1
      have hw1 : w.valuation L (1 - ψ a' x₀) = 1 := by
        rw [Valuation.map_sub_swap, ← map_one (ψ a'), ← map_sub]
        exact valuation_eq_one2 (ψ a') (P a') w (hP a') hunit.2
      rw [maxZero_divDef_eq_zero q hw0 hw1]
      have h := h22.2.2 x6 ((q : ℚ) * c) (padicNorm_le_one hc) hcong hw0 (P a') (hP a')
      rw [h20] at h
      linarith
    · have h := h22.2.1 x6
      rw [h20] at h
      linarith
  ·
    obtain ⟨γ, hγ⟩ := x8 (C' a)
    rw [← h16] at hγ
    rw [sub_zero]
    refine (x4 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ h15 ?_).2.1 x6
    intro f hf
    by_cases h0 : MvPolynomial.eval (NSEq.coeff2 d x₀) f = 0
    · simp [sumEvalPderiv, h0]
    obtain ⟨l, -, hl⟩ := hsym f hf h0
    rw [sumEval_mul_eq_mul _ C' v x V f l hl]
    exact padicNorm_le_one (hint a ha l)

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
