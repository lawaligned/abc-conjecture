import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.EqGtDefClassicalValuationField
import Arithmetic.ExplicitBounds.NSEqAbsNorm.ComapMapRingEquivToRingEquiv
import Arithmetic.ExplicitBounds.NSEqAbsNorm.SubLogEqPadicValRatMul
import Arithmetic.ExplicitBounds.NSEqAbsNorm.ZeroLtSubLog

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open NumberField IsDedekindDomain NS393.NSAddLePow
  NS393.NSEqAbsNorm

namespace FieldNumberImpFieldNumber2

section Base
variable {L : Type} [Field L] [NumberField L]

def powOneDiv (w : NSEq.heightOneSpectrumSectionVariable L) (q : ℕ) : NNReal := ⟨(q : ℝ) ^ (1 /
    (NSEq.subLogValuation w (q : L) : ℝ)), by positivity⟩

theorem one_lt_powOne {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q) : 1 <
    powOneDiv w q := by
  rw [← NNReal.coe_lt_coe]
  exact Real.one_lt_rpow (by exact_mod_cast hw.1.one_lt)
    (div_pos one_pos (by exact_mod_cast NSEqAbsNorm.NSAbsExistsLies.zero_lt_lt hw))

theorem adicAbv_eq_pow_sub {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q) {y : L} (hy :
    y ≠ 0) :
    w.adicAbv (one_lt_powOne hw) y = (q : ℝ) ^ (-NSEq.divDefValuationLe w q y) := by
  have fn94 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show ((WithZeroMulInt.toNNReal (ne_zero_of_lt (one_lt_powOne hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ fn94, NNReal.coe_zpow]
  have h1 : (WithZero.unzero fn94).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero fn94]
    rfl
  rw [h1, show ((powOneDiv w q : NNReal) : ℝ) = (q : ℝ) ^ (1 / (NSEq.subLogValuation w (q : L) : ℝ))
      from rfl,
    ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  simp only [NSEq.divDefValuationLe, NSEq.subLogValuation]
  push_cast
  ring

end Base

section Sec50
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

def adicAbvCompEq (ψ : F →ₐ[ℚ] L) {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w q) :
    AbsoluteValue F ℝ :=
  (w.adicAbv (one_lt_powOne hw)).comp (f := ψ.toRingHom) ψ.toRingHom.injective

theorem adicAbv_eq_pow_sub_divDef (ψ : F →ₐ[ℚ] L) {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w
    q) {y : F} (hy : y ≠ 0) :
    adicAbvCompEq ψ hw y = (q : ℝ) ^ (-NSEq.divDefValuationLe w q (ψ y)) :=
  adicAbv_eq_pow_sub hw ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hy)

theorem isNonarchimedean_adicAbv2 (ψ : F →ₐ[ℚ] L) {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw :
    NSEq.LiesOver2 w q) :
    IsNonarchimedean (adicAbvCompEq ψ hw) :=
  fun x y => by
    have h := HeightOneSpectrum.isNonarchimedean_adicAbv w (one_lt_powOne hw) (ψ x) (ψ y)
    rw [← map_add] at h
    exact h

theorem adicAbv_eq_padicNorm (ψ : F →ₐ[ℚ] L) {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2 w
    q) (z : ℚ) :
    adicAbvCompEq ψ hw z = padicNorm q z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have e0 : (NSEq.subLogValuation w (q : L) : ℝ) ≠ 0 :=
      by exact_mod_cast (NSEqAbsNorm.NSAbsExistsLies.zero_lt_lt hw).ne'
  rw [adicAbv_eq_pow_sub_divDef ψ hw (Rat.cast_ne_zero.2 hz), map_ratCast, NSEq.divDefValuationLe,
      NSEqAbsNorm.NSMulEqAdd.subLog_eq_padicValRat_mul hw hz,
    padicNorm.eq_zpow_of_nonzero hz]
  push_cast
  rw [mul_div_cancel_right₀ _ e0, ← Real.rpow_intCast]
  push_cast
  rfl

theorem sub_logb_adicAbv_eq (ψ : F →ₐ[ℚ] L) {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw :
    NSEq.LiesOver2 w q) {y : F} (hy : y ≠ 0) :
    -Real.logb q (adicAbvCompEq ψ hw y) = NSEq.divDefValuationLe w q (ψ y) := by
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  rw [adicAbv_eq_pow_sub_divDef ψ hw hy, Real.logb_rpow (by linarith) hq.ne', neg_neg]

end Sec50

theorem max_zero_add_max (a b : ℝ) (h : ¬ (0 < a ∧ 0 < b)) : max a 0 + max b 0 - max (-a) 0 ≤
    max a b := by
  have la := le_max_left a b
  have lb := le_max_right a b
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.2 ha)]
    rcases not_and_or.1 h with h' | h' <;> linarith

section Pred2
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

theorem divDef_eq_subLog_div {ψ : F →ₐ[ℚ] L} {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2
    w q) {P : NSEq.heightOneSpectrumSectionVariable F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F} (hy : y ≠ 0) :
    NSEq.divDefValuationLe w q (ψ y) = (NSEq.subLogValuation P y : ℝ) / (NSEq.subLogValuation P
        (q : F) : ℝ) := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
  have h8 : P.valuation F π ≠ 0 := by
    rw [hπ]
    exact WithZero.exp_ne_zero
  have h9 : π ≠ 0 := (Valuation.ne_zero_iff _).1 h8
  have h10 : ψ π ≠ 0 := (map_ne_zero_iff ψ ψ.toRingHom.injective).2 h9
  have key : ∀ z : F, z ≠ 0 → NSEq.subLogValuation w (ψ z) = NSEq.subLogValuation P z *
      NSEq.subLogValuation w (ψ π) := by
    intro z hz
    have h11 : P.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    have hu : z / π ^ NSEq.subLogValuation P z ≠ 0 := div_ne_zero hz (zpow_ne_zero _ h9)
    have h6 : WithZero.log (P.valuation F (z / π ^ NSEq.subLogValuation P z)) = 0 := by
      rw [map_div₀, map_zpow₀, WithZero.log_div h11 (zpow_ne_zero _ h8), WithZero.log_zpow, hπ,
        WithZero.log_exp]
      simp [NSEq.subLogValuation]
    have h14 : P.valuation F (z / π ^ NSEq.subLogValuation P z) = 1 := by
      rw [← WithZero.exp_log ((Valuation.ne_zero_iff (P.valuation F)).2 hu), h6,
          WithZero.exp_zero]
    have hwu := (NSEqAbsNorm.NSAbsExistsLies.valuation_eq_one_iff_valuation_eq_one hP hu).1 h14
    have hwz : w.valuation L (ψ z) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hz)
    have h15 : w.valuation L (ψ π) ≠ 0 := (Valuation.ne_zero_iff _).2 h10
    have h0 := congrArg WithZero.log hwu
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, WithZero.log_div hwz (zpow_ne_zero _ h15),
      WithZero.log_zpow, WithZero.log_one, smul_eq_mul] at h0
    rw [show NSEq.subLogValuation w (ψ z) = -WithZero.log (w.valuation L (ψ z)) from rfl,
      show NSEq.subLogValuation w (ψ π) = -WithZero.log (w.valuation L (ψ π)) from rfl]
    linear_combination -h0
  have h16 : P.valuation F π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have he : 0 < NSEq.subLogValuation w (ψ π) := NSEqAbsNorm.NSEq19.zero_lt_subLog3 w h10 ((hP
      π).1 h16)
  have hq : NSEq.subLogValuation w (q : L) = NSEq.subLogValuation P (q : F) * NSEq.subLogValuation w
      (ψ π) := by
    rw [← key _ (Nat.cast_ne_zero.2 hw.1.ne_zero), map_natCast]
  rw [NSEq.divDefValuationLe, key y hy, hq]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')

theorem zero_lt_subLog4 {ψ : F →ₐ[ℚ] L} {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2
    w q) {P : NSEq.heightOneSpectrumSectionVariable F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) : 0 < NSEq.subLogValuation P (q :
        F) := by
  have h : w.valuation L (ψ (q : F)) < 1 := by
    rw [map_natCast]
    exact (NSEqAbsNorm.NSAbsExistsLies.valuation_lt_one_iff_mem_asIdeal w q).2 hw.2
  exact NSEqAbsNorm.NSEq19.zero_lt_subLog3 P (Nat.cast_ne_zero.2 hw.1.ne_zero) ((hP _).2 h)

theorem maxZero_sub_le (ψ : F →ₐ[ℚ] L) {w : NSEq.heightOneSpectrumSectionVariable L} {q : ℕ} (hw : NSEq.LiesOver2
    w q) {y : F} (hy0 : y ≠ 0)
    (hy1 : y ≠ 1) :
    NSEq.maxZeroAdd (NSEq.divDefValuationLe w q) (ψ y) ≤ max (NSEq.divDefValuationLe w q
        (ψ y)) (NSEq.divDefValuationLe w q (ψ (1 - y))) := by
  unfold NSEq.maxZeroAdd
  rw [show (1 : L) - ψ y = ψ (1 - y) by simp]
  apply max_zero_add_max
  rintro ⟨ha, hb⟩
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have h1 : adicAbvCompEq ψ hw y < 1 := by
    rw [adicAbv_eq_pow_sub_divDef ψ hw hy0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h2 : adicAbvCompEq ψ hw (1 - y) < 1 := by
    rw [adicAbv_eq_pow_sub_divDef ψ hw (sub_ne_zero.2 hy1.symm)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h := isNonarchimedean_adicAbv2 ψ hw y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact absurd h (not_le.2 (max_lt h1 h2))

end Pred2

end FieldNumberImpFieldNumber2

open FieldNumberImpFieldNumber2 in
theorem fieldNumber31 : FieldNumberImpFieldNumber2 := by
  intro hB F L _ _ _ _ ψ w q d x₀ u γ hd hw hx0 hx1 x2 hs 𝒮 hsym
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have h8 : (0 : ℝ) < q := by linarith
  have h9 : 0 < d := hd ▸ Module.finrank_pos
  have h10 := adicAbv_eq_padicNorm ψ hw
  set A := adicAbvCompEq ψ hw with hA
  have h11 : ∀ f ∈ 𝒮, A (sumEvalPderiv (NSEq.coeff2 d x₀) u f : F) ≤ 1 := fun f hf => by
    rw [h10]
    exact_mod_cast hsym f hf
  obtain ⟨h1, h2⟩ := hB F A d x₀ u γ hd hx0 hx1 x2 (Or.inl (isNonarchimedean_adicAbv2 ψ hw)) h11
  have h14 : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  have la : -Real.logb q (A x₀) = NSEq.divDefValuationLe w q (ψ x₀) := sub_logb_adicAbv_eq ψ hw hx0
  have lb : -Real.logb q (A (1 - x₀)) = NSEq.divDefValuationLe w q (ψ (1 - x₀)) :=
      sub_logb_adicAbv_eq ψ hw h14
  have lc : -Real.logb q (A (NSAddLePow.fn75 x₀ u)) = NSEq.divDefValuationLe w q (ψ (NSAddLePow.fn75 x₀
      u)) := sub_logb_adicAbv_eq ψ hw hs
  have pa : 0 < A x₀ := A.pos hx0
  have pb : 0 < A (1 - x₀) := A.pos h14
  have pc : 0 < A (NSAddLePow.fn75 x₀ u) := A.pos hs
  have hcusp := maxZero_sub_le ψ hw hx0 hx1
  have h15 : Real.logb q (min (A x₀) (A (1 - x₀))) ≤
      -max (NSEq.divDefValuationLe w q (ψ x₀)) (NSEq.divDefValuationLe w q (ψ (1 - x₀))) := by
    have e1 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_left (A x₀) (A (1 - x₀)))
    have e2 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_right (A x₀) (A (1 - x₀)))
    rcases le_total (NSEq.divDefValuationLe w q (ψ x₀)) (NSEq.divDefValuationLe w q (ψ (1 -
        x₀))) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  refine ⟨?_, fun x3 => ?_, fun x3 ρ hρ hcong h16 P hP => ?_⟩
  · have hfac : A (d.factorial : F) = (q : ℝ) ^ (-(padicValNat q d.factorial : ℝ)) := by
      have e : ((d.factorial : ℚ) : F) = (d.factorial : F) := Rat.cast_natCast _
      rw [← e, h10, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast d.factorial_ne_zero),
          padicValRat.of_nat, Rat.cast_zpow, Rat.cast_natCast, ← Real.rpow_intCast]
      simp
    have hmax : max 1 (A (d.factorial : F))⁻¹ = (q : ℝ) ^ (padicValNat q d.factorial : ℝ) := by
      rw [hfac, ← Real.rpow_neg h8.le, neg_neg]
      exact max_eq_right (Real.one_le_rpow hq.le (Nat.cast_nonneg _))
    rw [hmax] at h1
    have hK : 0 < 4 * (d : ℝ) * 4 ^ d := by positivity
    have h6 := Real.logb_le_logb_of_le hq pc h1
    rw [Real.logb_mul (by positivity) (lt_min pa pb).ne', Real.logb_pow,
        Real.logb_mul hK.ne' (by positivity),
      Real.logb_rpow h8 hq.ne'] at h6
    nlinarith
  · obtain ⟨hle, -⟩ := h2 q hw.1 x3 h10
    have := Real.logb_le_logb_of_le hq pc hle
    linarith
  · have hA1 : A x₀ = 1 := by
      rw [hA, adicAbv_eq_pow_sub_divDef ψ hw hx0]
      simp [NSEq.divDefValuationLe, NSEq.subLogValuation, h16]
    have hlt := (h2 q hw.1 x3 h10).2 ρ hρ hcong hA1
    have hpos : 0 < NSEq.divDefValuationLe w q (ψ (NSAddLePow.fn75 x₀ u)) := by
      rw [hA, adicAbv_eq_pow_sub_divDef ψ hw hs] at hlt
      by_contra hc
      push Not at hc
      exact absurd hlt (not_lt.2 (Real.one_le_rpow hq.le (by linarith)))
    have h17 : (0 : ℝ) < NSEq.subLogValuation P (q : F) := by exact_mod_cast zero_lt_subLog4 hw hP
    rw [divDef_eq_subLog_div hw hP hs] at hpos ⊢
    have hPs : 0 < NSEq.subLogValuation P (NSAddLePow.fn75 x₀ u) :=
        by exact_mod_cast (div_pos_iff_of_pos_right h17).1 hpos
    have h18 : (1 : ℝ) ≤ NSEq.subLogValuation P (NSAddLePow.fn75 x₀ u) :=
        by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
    exact div_le_div_of_nonneg_right h18 h17.le

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
