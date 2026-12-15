import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.EqGtDefClassicalValuationField

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open Polynomial NumberField IsDedekindDomain NS393.NSAddLePow

namespace FieldNumberImpFieldNumber3

theorem sumEval_eq_gt_sum_mul_eq_sum {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) :
    sumEvalPderiv t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * sumEvalPderiv t (v b) f := by
  simp only [sumEvalPderiv, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem padicNorm_le_one {q : ℕ} [Fact q.Prime] {r : ℚ} (h : 0 ≤ padicValRat q r) :
    padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_le) (by omega)

theorem padicNorm_sumEval_coeff_smul {F ι : Type} [Field F] [NumberField F] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} {q : ℕ} [Fact q.Prime]
    {C : Matrix (Fin s) (Fin s) ℚ} (hG : FinrankEqAnd d s e x₀ v x V) (a : Fin s)
    (hC : ExistsZeroLe q x ((C * V) a)) :
    ∀ f ∈ addSubOne (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      padicNorm q (sumEvalPderiv (NSEq.coeff2 d x₀) ((((q : ℚ) • C) * v) a) f) ≤ 1 := by
  intro f hf
  have h6 : (((q : ℚ) • C) * v) a = fun l' => ∑ b, ((q : ℚ) * C a b) * v b l' := by
    funext l'
    simp [Matrix.mul_apply, Matrix.smul_apply]
  rw [h6, sumEval_eq_gt_sum_mul_eq_sum]
  by_cases h0 : MvPolynomial.eval (NSEq.coeff2 d x₀) f = 0
  · simp [sumEvalPderiv, h0]
  obtain ⟨l, -, hV⟩ := hG.2.2.2.2.2 f hf h0
  obtain ⟨c, hc, hl⟩ := hC
  have key : ∑ b, (q : ℚ) * C a b * sumEvalPderiv (NSEq.coeff2 d x₀) (v b) f =
      q * ((C * V) a l / x l - c * padicValRat q (x l)) + (q * c) * padicValRat q (x l) := by
    simp only [← hV, Matrix.mul_apply, Finset.sum_div]
    rw [mul_sub, Finset.mul_sum]
    ring_nf
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [key]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
  · have h1 := (padicNorm.padicNorm_p_lt_one_of_prime (p := q)).le
    have h2 := padicNorm_le_one (hl l)
    nlinarith [padicNorm.nonneg (p := q) ((C * V) a l / x l - c * padicValRat q (x l))]
  · have h1 := padicNorm_le_one hc
    have h2 := padicNorm.of_int (p := q) (padicValRat q (x l))
    nlinarith [padicNorm.nonneg (p := q) (q * c)]

theorem divDef_mul_eq_divDef {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) {y z : L}
    (hy : y ≠ 0)
    (hz : z ≠ 0) : NSEq.divDefValuationLe w q (y * z) = NSEq.divDefValuationLe w q y +
        NSEq.divDefValuationLe w q z := by
  unfold NSEq.divDefValuationLe NSEq.subLogValuation
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  push_cast
  ring

theorem subLog_ne_zero {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : NSEq.LiesOver2 w q) :
    NSEq.subLogValuation w (q : L) ≠ 0 := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have h8 : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have h := (WithZero.log_lt_log h8 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold NSEq.subLogValuation
  omega

theorem divDef_pow_eq {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : NSEq.LiesOver2 w q) (s : ℕ) :
    NSEq.divDefValuationLe w q ((q : L) ^ s) = s := by
  have h : (NSEq.subLogValuation w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (subLog_ne_zero hw)
  have hp : NSEq.subLogValuation w ((q : L) ^ s) = s * NSEq.subLogValuation w (q : L) := by
    unfold NSEq.subLogValuation
    rw [map_pow, WithZero.log_pow]
    ring
  unfold NSEq.divDefValuationLe
  rw [hp]
  push_cast
  field_simp

end FieldNumberImpFieldNumber3

open FieldNumberImpFieldNumber3 in
theorem fieldNumber47 : FieldNumberImpFieldNumber3 := by
  intro _ h9 x2 x3 F L ι _ _ _ _ d s e x₀ v x V ψ w q C hG hw x4 hC x5
  have : Fact q.Prime := ⟨hw.1⟩
  set K : ℝ := d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))
  set C' : Matrix (Fin s) (Fin s) ℚ := (q : ℚ) • C with hC'
  set N := eqGtDefClassicalValuationField x₀ ψ (C' * v) with hN
  obtain ⟨hd, hx0, hx1, -, x6, -⟩ := id hG
  have hq : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hD0 : (eqGtDefClassicalValuationField x₀ ψ (C * v)).det ≠ 0 := by
    rw [h9]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) x4
  have h10 : N.det = (q : L) ^ s * (eqGtDefClassicalValuationField x₀ ψ (C * v)).det := by
    rw [hN, h9, h9, hC', Matrix.det_smul, Fintype.card_fin]
    push_cast
    ring
  have hentry : ∀ a a', N a a' ≠ 0 →
      NSEq.maxZeroAdd (NSEq.divDefValuationLe w q) (ψ a' x₀) - K - 0 ≤
          NSEq.divDefValuationLe w q (N a a') := by
    intro a a' h8
    have h11 : NSAddLePow.fn75 x₀ ((C' * v) a) ≠ 0 := fun h0 => h8 (by simp [hN, eqGtDefClassicalValuationField, h0])
    have h6 : (C' * v) a = fun l => ∑ b, C' a b * v b l := by
      funext l
      simp [Matrix.mul_apply]
    obtain ⟨γ, hγ⟩ := x6 (C' a)
    rw [← h6] at hγ
    have hb := (x2 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ h11
      (padicNorm_sumEval_coeff_smul hG a (x5 a))).1
    simpa [hN, eqGtDefClassicalValuationField] using hb
  have h14 := x3 L w q s N
      (fun a' => NSEq.maxZeroAdd (NSEq.divDefValuationLe w q) (ψ a' x₀) - K)
          (fun _ _ => 0) hw
    (fun _ _ => le_refl 0) hentry (by rw [h10]; exact mul_ne_zero (pow_ne_zero _ hq) hD0)
  rw [h10, divDef_mul_eq_divDef w q (pow_ne_zero _ hq) hD0, FieldNumberImpFieldNumber3.divDef_pow_eq hw] at h14
  simp only [Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h14
  linarith

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
