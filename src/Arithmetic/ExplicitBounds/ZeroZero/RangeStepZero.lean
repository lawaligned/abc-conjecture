import Arithmetic.ExplicitBounds.ZeroZero.ZeroLtLamDef
import Arithmetic.CoreLib.NSDivMulPow.NrmEqEqAverageEq

open scoped NNReal
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone

section
variable {A : GlobalSystem} {d : DegreeFn A}

private theorem integralIn_indic_one (U : A.M.Sub Unit) : ProjLine.IntegralIn (RFiltration.indic U : A.M.F) 1 := by
  refine ⟨fun a => ?_, RFiltration.indic_step_eq_top U (by norm_num),
    RFiltration.indic_step_eq_bot U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_nonpos
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [RFiltration.indic_step_eq_le, h₀, h₁]

private theorem ge_zero_smul_eq (N : ℕ) (y : A.M.F) :
    d.D ((N : ℝ≥0) • y) = N * d.D y := by
  simpa using d.smul_eq_mul2 (N : ℝ≥0) 0 y

private theorem sub_deg_step_le {y : A.M.F} {R : ℕ} (r3 : A.RangeStepFinite y) (hy : ProjLine.IntegralIn y R)
    (l : ℤ) : -d.deg (y.step l) ≤ d.D y := by
  have hsum := d.subSum_eq_sub_sum (GlobalSystem.Struct24.triv A) r3 hy
  simp only [d.subSum_triv_eq, d.degAdd_triv_eq_deg] at hsum
  have nonneg : ∀ i : ℤ, 0 ≤ -d.deg (y.step i) := fun i => neg_nonneg.2 (d.nonpos _ (r3.2 _))
  rw [hsum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (fun i _ => nonneg i) hl
  · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun i _ => nonneg i)
    rcases le_or_gt l (-(R : ℤ)) with hle | hgt
    · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
      rw [hy.2.1, top_le_iff] at mono
      rw [mono, d.deg_top_sub_eq_zero, neg_zero]
    · have hR : (R : ℤ) + 1 ≤ l := by
        by_contra hc
        exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
      have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
      rw [hy.2.2, le_bot_iff] at mono
      rw [mono, d.deg_bot_sub_eq_zero, neg_zero]

private theorem le_add_mul_log {C : ℝ} (hC : d.ZeroLtImp14 C) {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (r3 : A.RangeStepFinite y) (r4 : A.RangeStepFinite z) (hy : ProjLine.IntegralIn y R) (hz : ProjLine.IntegralIn z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  simpa only [d.subSum_triv_eq] using d.subSum_le_subSum_add (GlobalSystem.Struct24.triv A) hC one_pos
    (by exact_mod_cast hR) r3 r4 (stepEq_one_iff_integralIn.2 hy) (stepEq_one_iff_integralIn.2 hz)

end

namespace LevelDefImp
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {K : LevelDefImp d n}

namespace LeZeroLt
variable (h : K.LeZeroLt)
include h

private theorem field_mul_field_mul_log_mul_field :
    K.level.field105 * K.level.field9 * Real.log (2 * K.level.field9 / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.level.field105 := K.level.structField.nonneg
  have h8 : (1 : ℝ) ≤ K.level.field9 := by exact_mod_cast K.level.oneLeField
  have dimOf : Real.log (2 * K.level.field9 / 1) ≤ 2 * K.level.field9 := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc K.level.field105 * K.level.field9 * Real.log (2 * K.level.field9 / 1)
      ≤ K.level.field105 * K.level.field9 * (2 * K.level.field9) := by gcongr
    _ = 2 * K.level.field105 * (K.level.field9 : ℝ) ^ 2 := by ring
    _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.mul_mul_add
    _ ≤ K.J := div_le_self h.zero_lt24.le (h.one_le_pow2 60)
    _ ≤ K.D₀ := h.low.2.2.1

private theorem integralIn_field {y : A.M.F} {c : ℕ} (hy : ProjLine.IntegralIn y (c * K.ρ))
    (hc : c ≤ K.Q ^ 60) : ProjLine.IntegralIn y K.level.field9 :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

private theorem mul_le_pow_mul {c : ℝ} {i : ℕ} (hc : c ≤ (K.Q : ℝ) ^ i) :
    c * K.D₀ ≤ (K.Q : ℝ) ^ i * K.ρ * K.D₀ := by
  have h6 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le17
  exact mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right (h.zero_lt_pow3 i).le h6))
    h.zero_lt17.le

private theorem pow_mul_le_pow {i j : ℕ} (hij : i ≤ j) :
    (K.Q : ℝ) ^ i * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ j * K.ρ * K.D₀ := by
  have := h.zero_lt17
  gcongr
  exact h.one_le21

end LeZeroLt

theorem RangeStepAndIntegralIn.low (h : K.LeZeroLt) {c : ℕ} {y : A.M.F} (hy : K.RangeStepAndIntegralIn c y)
    (hc : c ≤ K.Q ^ 60) : K.level.Pred65 y :=
  ⟨hy.1, h.integralIn_field hy.2.1 hc,
    hy.2.2.trans ((h.mul_le_pow_mul (by exact_mod_cast hc)).trans h.low.2.1)⟩

theorem RangeStepAndIntegralIn.andIntegral (h : K.LeZeroLt) {c : ℕ} {y : A.M.F} (hy : K.RangeStepAndIntegralIn c y)
    (hc : c ≤ K.Q ^ 10) : K.AndIntegralInPow y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (h.mul_le_pow_mul (by exact_mod_cast hc))⟩

theorem AndIntegralInPow.low (h : K.LeZeroLt) {y : A.M.F} (hy : K.AndIntegralInPow y) : K.level.Pred65 y :=
  ⟨hy.1, h.integralIn_field hy.2.1 (Nat.pow_le_pow_right (by have := h.le7; omega) (by norm_num)),
    hy.2.2.trans ((h.pow_mul_le_pow (by norm_num : 10 ≤ 60)).trans h.low.2.1)⟩

theorem RangeStepAndIntegralIn.mono (h : K.LeZeroLt) {c c' : ℕ} {y : A.M.F} (hy : K.RangeStepAndIntegralIn c y)
    (hc : c ≤ c') : K.RangeStepAndIntegralIn c' y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.zero_lt17.le)⟩

theorem smul_eq10 (g : RenamingGroup) {y : A.M.F} (hy : A.RangeStepFinite y) : d.D (g • y) = d.D y :=
  d.eqEq_eq5 g hy

theorem nrm_smul_average_eq (g : RenamingGroup) {y : A.M.F} (hy : A.RangeStepFinite y) : nrm (g • y).average2 = nrm y.average2 :=
  NSDivMulPow.nrm_eqEq_average_eq g y

theorem RangeStepAndIntegralIn.smul (h : K.LeZeroLt) (g : RenamingGroup) {c : ℕ} {y : A.M.F} (hy : K.RangeStepAndIntegralIn c y) :
    K.RangeStepAndIntegralIn c (g • y) :=
  ⟨hy.1.eqEq9 g, NSAbsDivLam.integralIn_eqEq hy.2.1 g, (d.eqEq_eq5 g hy.1).trans_le hy.2.2⟩

theorem IntegralInAndLe.smul (h : K.LeZeroLt) (g : RenamingGroup) {y : A.M.F} (hf : A.RangeStepFinite y) (hy : K.IntegralInAndLe y) :
    K.IntegralInAndLe (g • y) :=
  ⟨NSAbsDivLam.integralIn_eqEq hy.1 g, (d.eqEq_eq5 g hf).trans_le hy.2⟩

theorem AndIntegralInPow.smul (h : K.LeZeroLt) (g : RenamingGroup) {y : A.M.F} (hy : K.AndIntegralInPow y) :
    K.AndIntegralInPow (g • y) :=
  ⟨hy.1.eqEq9 g, NSAbsDivLam.integralIn_eqEq hy.2.1 g, (d.eqEq_eq5 g hy.1).trans_le hy.2.2⟩

theorem RangeStepAndIntegralIn.aux14 (h : K.LeZeroLt) {c c' : ℕ} {y y' : A.M.F} (hy : K.RangeStepAndIntegralIn c y)
    (hy' : K.RangeStepAndIntegralIn c' y') (hc : c + c' ≤ K.Q ^ 60) : K.RangeStepAndIntegralIn (c + c' + 1) (y ⊞₂ y') := by
  obtain ⟨r3, hI, hD⟩ := hy
  obtain ⟨x2, hI', hD'⟩ := hy'
  have hB := le_add_mul_log K.level.structField.box K.level.oneLeField r3 x2
    (h.integralIn_field hI ((Nat.le_add_right _ _).trans hc))
    (h.integralIn_field hI' ((Nat.le_add_left _ _).trans hc))
  have mulLogMul := h.field_mul_field_mul_log_mul_field
  have hR : c * K.ρ + c' * K.ρ ≤ (c + c' + 1) * K.ρ := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨r3.box x2, (hI.box hI').mono hR, ?_⟩
  push_cast
  linarith

theorem RangeStepAndIntegralIn.smul_mul2 (h : K.LeZeroLt) (N : ℕ) {c : ℕ} {y : A.M.F} (hy : K.RangeStepAndIntegralIn c y) :
    K.RangeStepAndIntegralIn (N * c) ((N : ℝ≥0) • y) := by
  refine ⟨hy.1.smul _, by rw [mul_assoc]; exact hy.2.1.smul N, ?_⟩
  rw [ge_zero_smul_eq, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hy.2.2 (Nat.cast_nonneg N)

theorem IntegralInAndLe.rangeStep_one_ge_zero (h : K.LeZeroLt) {y : A.M.F} (hf : A.RangeStepFinite y)
    (hy : K.IntegralInAndLe y) : K.RangeStepAndIntegralIn 1 ((K.k : ℝ≥0) • y) := by
  refine ⟨hf.smul _, (hy.1.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
  rw [Nat.cast_one, one_mul, ge_zero_smul_eq]
  exact (mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)).trans h.nodes.2.2

theorem RangeStepAndIntegralIn.aux29 (h : K.LeZeroLt) {c : ℕ} {y : A.M.F} (hy : K.RangeStepAndIntegralIn c y) (l : ℤ) :
    A.Struct70 (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀ :=
  ⟨hy.1.2 l, (sub_deg_step_le hy.1 hy.2.1 l).trans hy.2.2⟩

theorem andIntegral_ge_zero_smul (h : K.LeZeroLt) (N : ℕ) {T : A.M.Sub Unit} {x : A.M.F}
    (hT : A.Struct70 T) (h8 : -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀) (hN : N ≤ K.ρ) (hx : K.RangeStepAndIntegralIn 1 x) :
    K.AndIntegralInPow ((N : ℝ≥0) • RFiltration.indic T) ∧ K.AndIntegralInPow (x ⊞₂ (N : ℝ≥0) • RFiltration.indic T) := by
  obtain ⟨fx, x2, h9⟩ := hx
  have zeroLt4 := h.zero_lt17
  have h6 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le17
  have h10 : A.RangeStepFinite ((N : ℝ≥0) • RFiltration.indic T) := (GlobalSystem.RangeStepFinite.indic hT).smul _
  have h11 : ProjLine.IntegralIn ((N : ℝ≥0) • RFiltration.indic T : A.M.F) (N * 1) := (integralIn_indic_one T).smul N
  have h14 : d.D ((N : ℝ≥0) • RFiltration.indic T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have := h.zero_lt_pow3 9
    have := neg_nonneg.2 (d.nonpos _ hT)
    rw [ge_zero_smul_eq, d.indic_eq_sub_deg]
    calc (N : ℝ) * -d.deg T ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
  have h15 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (h.mul_pow_le_pow3 (i := 0) (j := 10) (by norm_num))
  have h16 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨⟨h10, h11.mono (by rw [mul_one]; exact hN.trans h16),
    h14.trans (h.pow_mul_le_pow (by norm_num))⟩, ?_⟩
  have h17 : K.ρ ≤ K.level.field9 :=
    (Nat.le_mul_of_pos_left _ (h.one_le_pow4 60)).trans h.low.1
  have hB := le_add_mul_log K.level.structField.box K.level.oneLeField fx h10
    (x2.mono (by rw [one_mul]; exact h17)) (h11.mono (by rw [mul_one]; exact hN.trans h17))
  have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h15
  refine ⟨fx.box h10, (x2.box h11).mono (by omega), ?_⟩
  have mulLogMul := h.field_mul_field_mul_log_mul_field
  have h18 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left zeroLt4.le (one_le_mul_of_one_le_of_one_le (h.one_le_pow2 9) h6)
  have h19 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
    have e := h.mul_pow_le_pow2 (i := 9) (j := 10) (by norm_num)
    calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by gcongr
  rw [Nat.cast_one, one_mul] at h9
  linarith

theorem rangeStep_zero (h : K.LeZeroLt) : K.RangeStepAndIntegralIn 0 0 :=
  ⟨GlobalSystem.RangeStepFinite.trivObj, by rw [zero_mul]; exact ProjLine.IntegralIn.trivObj,
    by rw [d.zero_eq8, Nat.cast_zero, zero_mul]⟩

end LevelDefImp

end ExplicitBounds2.ZeroZero2
