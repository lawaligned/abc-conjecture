module

public import Arithmetic.CoreLib.Networks.PairedEqBoolNeZero
public import Arithmetic.CoreLib.Networks.EqOptionNeZero
public import Arithmetic.CoreLib.Networks.GaussianRealLtOne

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAddOneMul2

section eq9
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : LabelledNetwork A} (n : ℕ) {h : ℝ}

theorem unitEq_one_add_sub (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (unitEqGtPiProdFin (1 + h) c n).fn243 F - (1 + h + 7 * c.field23) * Real.log (n + 1) -
      n * (paired (1 + h) (LabelledNetwork.eqEq8 A) c).fn243 F ≤
    (paired 1 ((eqBoolFin c n 1 h).up (-(eqBoolFin c n 1 h).mul2 F)) (LabelledNetwork.eqEq8 A)).fn243 F := by
  have h2 := eqBool_mul_le_mul F c n zero_le_one hh hc
  have h3 := eqGt_add_unit_eq F c n zero_le_one hh hc le_rfl
  rw [paired_eq_paired_add, unitEqGtPiProdFin]
  linarith

theorem paired_one_eqBool_one (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (paired 1 ((eqBoolFin c n 1 h).up (-(eqBoolFin c n 1 h).mul2 F)) (c.rescaleBy (h / (1 + h)))).fn243 F ≤
      (n + h / (1 + h)) * (paired (1 + h) (LabelledNetwork.eqEq8 A) c).fn243 F +
      (paired (1 + h) (LabelledNetwork.eqEq8 A) (c.rescaleBy 0)).fn243 F / (1 + h) - (unitEqGtPiProdFin (1 + h) c n).fn243 F +
      (1 + 7 * (1 + h / (1 + h)) * c.field23) * Real.log (n + 1) := by
  have h1 := paired_le_paired_eqEq_add_mul F 1 (paired_eqBool_ne_zero c n hc eqEq_ne_zero3 1 (δ := 1) (h := h)) eqEq_ne_zero3
    (paired_eqBool_ne_zero c n hc eqEq_ne_zero3 0)
  have h3 := eqGt_add_unit_eq F c n zero_le_one hh hc le_rfl
  have h4 := paired_eqBool_rescaleBy_div F c n one_pos hh hc le_rfl
  rw [paired_eqEq_eq_zero F zero_le_one] at h1
  rw [paired_eq_paired_add, unitEqGtPiProdFin]
  have hl : 1 + h ≠ 0 := by positivity
  set P := (paired (1 + h) (LabelledNetwork.eqEq8 A) c).fn243 F
  set P₀ := (paired (1 + h) (LabelledNetwork.eqEq8 A) (c.rescaleBy 0)).fn243 F
  set Λ := Real.log (Fintype.card A)
  set ν := Real.log (n + 1)
  have collect : h / (1 + h) * ((n + 1) * (P + (1 + h) * Λ) + 7 * c.field23 * ν) +
      1 / (1 + h) * (n * (P + (1 + h) * Λ) + (P₀ + (1 + h) * Λ)) =
      (n + h / (1 + h)) * P + P₀ / (1 + h) + (1 + h) * (n + 1) * Λ + 7 * (h / (1 + h)) * c.field23 * ν := by
    field_simp
    ring
  linarith
end eq9

def powMulPow (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def fn78 (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (powMulPow σ b Ξ) / Ξ⌋₊

theorem tendsto_powMul_atTop {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (powMulPow σ b) atTop atTop := by
  have h1 : Tendsto (fun Ξ : ℕ => (Ξ : ℝ) * (σ ^ 2 / 2) + -b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ h1).congr fun Ξ => ?_
  rw [powMulPow]
  ring

theorem tendsto_eq_gt_add_one_div_exp {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((fn78 σ b Ξ : ℝ) + 1) / Real.exp (powMulPow σ b Ξ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_exp_atTop.comp (tendsto_powMul_atTop hσ b)).inv_tendsto_atTop
  have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add h1
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h2
  have h3 : (fn78 σ b Ξ : ℝ) ≤ Real.exp (powMulPow σ b Ξ) / Ξ := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  simp only [Pi.inv_apply, Function.comp]
  rw [add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', inv_mul_eq_div]
  linarith

theorem powMul_sub_log_le (σ b : ℝ) {Ξ : ℕ} (h6 : 0 < Ξ) : powMulPow σ b Ξ - Real.log Ξ ≤ Real.log (fn78 σ b Ξ + 1) := by
  have h := Real.log_le_log (by positivity) (Nat.lt_floor_add_one (Real.exp (powMulPow σ b Ξ) / Ξ)).le
  rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h

variable {F : Flat} {I : Finset BitIdx} {x : VarPath BitIdx} {b ε : ℝ}

abbrev eqOptionRescaleByOne (I : Finset BitIdx) (x : VarPath BitIdx) (ε : ℝ) (Ξ j : ℕ) : LabelledNetwork (CMFieldProperties I j) :=
  (eqOptionExistsMemAbbrev I j x).rescaleBy ((1 + ε) * Ξ)

theorem eqEq_eq_eqBool_eqOption (Ξ j : ℕ) : eqEqBoolRescaleBy F I x b ε Ξ j = (eqBoolFin (eqOptionRescaleByOne I x ε Ξ j) (fn78 (field41 I x) b Ξ) 1 ε).up
    (-(eqBoolFin (eqOptionRescaleByOne I x ε Ξ j) (fn78 (field41 I x) b Ξ) 1 ε).mul2 F) := by
  rw [eqOptionRescaleByOne, mul_comm]
  rfl

theorem tendsto_eq_gt_eqOption (hε : 0 ≤ ε) (Ξ : ℕ) : Tendsto (fun j => (eqOptionRescaleByOne I x ε Ξ j).field23) hyperfilterDefFinsetBit (𝓝 0) :=
  (tendsto_eq_gt_eqOption_rescaleBy_field_atTop I x (by positivity)).mono_left Nat.hyperfilter_le_atTop

variable (hF : F.Pred35) (hx : x.IsTame) (hσ : 0 < field41 I x) (fn94 : OneGeZero F I x) (hε : 0 < ε)
include hF hx hσ fn94 hε

theorem one_add_mul_log {ϑ : ℝ} (h0 : 0 < ϑ) (h8 : ϑ < 1 - gaussianRealZeroOne2 (field41 I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (hyperfilterDefFinsetBit : Filter ℕ),
      (1 + ε) * (Real.log (fn78 (field41 I x) b Ξ + 1) + fn78 (field41 I x) b Ξ * (Ξ ^ 2 * field41 I x ^ 2 / 2) + Real.log ϑ) ≤
        (unitEqGtPiProdFin (1 + ε) (eqOptionRescaleByOne I x ε Ξ j) (fn78 (field41 I x) b Ξ)).fn243 F := by
  have hl : 0 < 1 + ε := by positivity
  have x2 := tendsto_eq_gt_add_one_div_exp hσ b
  have hlim := (tendsto_eq_gt_integralExp (field41 I x) b).sub x2
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt h8, x2.eventually_le_const one_pos] with Ξ h1 h2
  have hT := tendsto_eq_gt_unitEq_eqOption_rescaleBy_mul hF hx fn94 hl Ξ.cast_nonneg (-(Ξ * b))
  obtain ⟨N, hN, x3⟩ := tendsto_eq_gt_unitEq F hyperfilterDefFinsetBit (nonempty_cMFieldProperties I) hl (tendsto_eq_gt_eqOption hε.le Ξ)
    (tendsto_eq_gt_paired2 hF hx fn94 hl Ξ.cast_nonneg) hT (fn78 (field41 I x) b Ξ)
  have hQ : Real.exp (-(Ξ * b)) * Real.exp (Ξ ^ 2 * field41 I x ^ 2 / 2) = Real.exp (powMulPow (field41 I x) b Ξ) := by
    rw [← Real.exp_add, powMulPow, neg_add_eq_sub]
  have h9 := add_one_mul_pow_mul_sub_mul (ge_of_tendsto' hT fun _ => Network.zero_le14 F _ _) (Real.exp_pos _) (Real.exp_pos _)
    (by rwa [hQ, ← div_le_one (Real.exp_pos _)]) x3
  rw [hQ] at h9
  have hlt := (mul_lt_mul_of_pos_left h1 (by positivity)).trans_le h9
  filter_upwards [hN.eventually_const_lt hlt] with j hj
  have h10 : (unitEqGtPiProdFin (1 + ε) (eqOptionRescaleByOne I x ε Ξ j) (fn78 (field41 I x) b Ξ)).T ≠ 0 := fun h => by
    simp only [Network.ex, h, ite_true] at hj
    exact hj.not_ge (by positivity)
  rw [eq_exp_div2 F h10] at hj
  have h11 := (Real.log_le_iff_le_exp (by positivity)).2 hj.le
  rwa [Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp, le_div_iff₀' hl] at h11

theorem le_paired_one_eqEq2 {ϑ m : ℝ} (h0 : 0 < ϑ) (h8 : ϑ < 1 - gaussianRealZeroOne2 (field41 I x) b) (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (hyperfilterDefFinsetBit : Filter ℕ), m ≤ (paired 1 (eqEqBoolRescaleBy F I x b ε Ξ j) (LabelledNetwork.eqEq8 _)).fn243 F := by
  filter_upwards [one_add_mul_log hF hx hσ fn94 hε h0 h8] with Ξ h6
  set n := fn78 (field41 I x) b Ξ
  have hP := tendsto_eq_gt_paired_eqEq_eqOption_rescaleBy hF hx fn94 (s := 1 + ε) (by positivity) Ξ.cast_nonneg
  set K := Ξ ^ 2 * field41 I x ^ 2 / 2
  have hlim := (((((tendsto_eq_gt_eqOption (I := I) (x := x) hε.le Ξ).const_mul 7).const_add (1 + ε)).mul_const
    (Real.log (n + 1))).const_sub ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).sub (hP.const_mul (n : ℝ))
  filter_upwards [h6, nonempty_cMFieldProperties I, hlim.eventually_const_lt (u := m) (by linarith)] with j h1 h2 h3
  have h4 := unitEq_one_add_sub F n hε.le (c := eqOptionRescaleByOne I x ε Ξ j) (eqOption_ne_zero x)
  rw [eqEq_eq_eqBool_eqOption]
  linarith

theorem paired_one_eqEq_eqOption : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (hyperfilterDefFinsetBit : Filter ℕ),
    (paired 1 (eqEqBoolRescaleBy F I x b ε Ξ j) ((eqOptionExistsMemAbbrev I j x).rescaleBy (ε * Ξ))).fn243 F ≤ ε * Ξ * b + ε * Real.log Ξ + C := by
  have hl : 0 < 1 + ε := by positivity
  obtain ⟨ϑ, h0, h8⟩ := exists_between (sub_pos.2 (gaussianReal_lt_one hσ b))
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [one_add_mul_log hF hx hσ fn94 hε h0 h8, eventually_gt_atTop 0] with Ξ h6 hpos
  have hν := mul_le_mul_of_nonneg_left (powMul_sub_log_le (field41 I x) b hpos) hε.le
  rw [powMulPow] at hν
  set n := fn78 (field41 I x) b Ξ
  have hP := tendsto_eq_gt_paired_eqEq_eqOption_rescaleBy hF hx fn94 hl Ξ.cast_nonneg
  set K := Ξ ^ 2 * field41 I x ^ 2 / 2
  have hP₀ := tendsto_eq_gt_paired_eqEq_eqOption_rescaleBy hF hx fn94 hl le_rfl
  have hlim := (((hP.const_mul (n + ε / (1 + ε))).add (hP₀.div_const (1 + ε))).sub_const
    ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).add
    ((((tendsto_eq_gt_eqOption (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).const_add 1).mul_const
      (Real.log (n + 1)))
  have hK : (n + ε / (1 + ε)) * ((1 + ε) * K) = (1 + ε) * (n * K) + ε * K := by field_simp
  filter_upwards [h6, nonempty_cMFieldProperties I, hlim.eventually_lt_const
    (u := ε * Ξ * b + ε * Real.log Ξ + (1 - (1 + ε) * Real.log ϑ)) (by rw [hK]; simp; linarith)] with j h1 h2 h3
  have h4 := paired_one_eqBool_one F n hε.le (c := eqOptionRescaleByOne I x ε Ξ j) (eqOption_ne_zero x)
  have h9 : ε / (1 + ε) * ((1 + ε) * Ξ) = ε * Ξ := by field_simp
  rw [rescaleBy_eq_rescaleBy_mul, rescaleBy_eq_rescaleBy_mul, h9, zero_mul] at h4
  rw [mul_zero] at h3
  rw [eqEq_eq_eqBool_eqOption]
  linarith

end CoreLib.Networks.NSAddOneMul2
