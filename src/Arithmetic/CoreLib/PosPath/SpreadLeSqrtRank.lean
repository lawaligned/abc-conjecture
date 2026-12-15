module

public import Arithmetic.CoreLib.PosPath.IntegrableOnIoiZero
import Arithmetic.CoreLib.NSAverage.IntegrableEqGtMax

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace CoreLib
namespace PosPath
open ModularVal ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

structure MassUnivEq (F G : PosPath L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.fn269 - G.fn269
  eq_sub : ∀ r, fn87 F G r = ∫ a, max (a - r) 0 ∂μ

theorem massUniv (F G : PosPath L) : ∃ μ, MassUnivEq F G μ := by
  obtain ⟨μ, mass, int, mean, eq⟩ :=
    NSAverage.eq_eq2 (convexOn F G) (tendsto_atTop_zero4 F G) (tendsto_eq_gt_add_mul_rank_atBot F G)
  exact ⟨μ, mass, int, mean, fun r => (eq r).symm⟩

namespace MassUnivEq
variable {F G : PosPath L} {μ : Measure ℝ} (h : MassUnivEq F G μ)
include h

theorem isFiniteMeasure3 : IsFiniteMeasure μ := ⟨h.mass ▸ ENNReal.ofReal_lt_top⟩

theorem real_univ_eq : μ.real univ = rank L := by rw [Measure.real, h.mass, ENNReal.toReal_ofReal zero_le56]

theorem eq_integral_max_sub (r : ℝ) : fn87 G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.isFiniteMeasure3
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := funext fun a => by
    rw [← max_sub_sub_right, max_comm]
    congr 1 <;> ring
  have lin : Integrable (fun a => a + r) μ := h.integrable.add (integrable_const r)
  rw [e, integral_sub (NSAverage.integrable_eq_gt_zero h.integrable _) lin, ← h.eq_sub,
    integral_add h.integrable (integrable_const r), integral_const, h.mean, h.real_univ_eq, sub_eq_add_sub, smul_eq_mul]
  ring

theorem integrable_eq_gt_add (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ sqrtMulIntegralIoiZero (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.isFiniteMeasure3
  have e₁ : ∀ r, fn87 (F.shift s) G r = ∫ a, max (a + s - r) 0 ∂μ := fun r => by
    have : fn87 (F.shift s) G r = fn87 F G (r - s) := by
      rw [fn87, fn87, ← rel_shift_eq_rel s F.pt, ← shift_add, add_sub_cancel, shift_eq2]
    simp only [this, h.eq_sub, sub_sub_eq_add_sub]
  have e₂ : ∀ r, fn87 G (F.shift s) r = ∫ a, max (-(a + s) - r) 0 ∂μ := fun r => by
    have : fn87 G (F.shift s) r = fn87 G F (s + r) := by rw [fn87, fn87, shift_eq2, ← shift_add, add_comm]
    simp only [this, h.eq_integral_max_sub, neg_add', sub_sub]
  have key := NSAverage.integral_pow_eq (X := fun a => a + s) (by fun_prop) (h.integrable.add (integrable_const s))
  simp only [← e₁, ← e₂] at key
  rw [sqrtMul_pow_eq_integral_pow]
  exact (key ((integrableOn_ioi_zero4 _ _).add (integrableOn_ioi_zero4 _ _))).imp_right .symm

theorem integrable_eq_gt_pow3 : Integrable (fun a => a ^ 2) μ := by simpa only [add_zero] using (h.integrable_eq_gt_add 0).1

theorem sqrtMul_pow_eq_integral_pow : sqrtMulIntegralIoiZero F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have zero : F.shift 0 = F := PosPath.ext (shift_zero_eq _)
  simpa only [add_zero, zero] using (h.integrable_eq_gt_add 0).2

end MassUnivEq

theorem sqrtMul_shift_pow_eq (s : ℝ) (F G : PosPath L) :
    sqrtMulIntegralIoiZero (F.shift s) G ^ 2 = sqrtMulIntegralIoiZero F G ^ 2 + 2 * s * (F.fn269 - G.fn269) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := massUniv F G
  have := h.isFiniteMeasure3
  have e : (fun a : ℝ => (a + s) ^ 2) = fun a => a ^ 2 + 2 * s * a + s ^ 2 := funext fun a => by ring
  have lin := h.integrable.const_mul (2 * s)
  have aux22 : Integrable (fun a => a ^ 2 + 2 * s * a) μ := h.integrable_eq_gt_pow3.add lin
  rw [(h.integrable_eq_gt_add s).2, e, integral_add aux22 (integrable_const _), integral_add h.integrable_eq_gt_pow3 lin,
    integral_const_mul, integral_const, h.mean, h.real_univ_eq, h.sqrtMul_pow_eq_integral_pow, smul_eq_mul, mul_comm (rank L)]

theorem spread_le_sqrt_rank (F G : PosPath L) : spread F.pt G.pt ≤ √(rank L) * sqrtMulIntegralIoiZero F G := by
  obtain ⟨μ, h⟩ := massUniv F G
  have := h.isFiniteMeasure3
  have e : spread F.pt G.pt = ∫ a, |a| ∂μ := by
    have : spread F.pt G.pt = fn87 F G 0 + fn87 G F 0 := by simp only [fn87, shift_zero_eq, spread_eq_rel_add]
    rw [this, h.eq_sub, h.eq_integral_max_sub, ← integral_add (NSAverage.integrable_eq_gt_zero h.integrable 0)
      (NSAverage.integrable_eq_gt_zero (X := fun a => -a) h.integrable.neg 0)]
    simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  have cs := NSAverage.integral_abs_le_sqrt h.integrable h.integrable_eq_gt_pow3
  rwa [← e, h.real_univ_eq, ← h.sqrtMul_pow_eq_integral_pow, Real.sqrt_sq (zero_le_sqrtMul2 F G)] at cs

theorem sqrtMul_le_mul_sqrt {F G : PosPath L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : fn87 F G δ = 0) (h₂ : fn87 G F δ = 0) :
    sqrtMulIntegralIoiZero F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := massUniv F G
  have := h.isFiniteMeasure3
  replace h₁ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (NSAverage.integrable_eq_gt_zero h.integrable δ)).1 ((h.eq_sub δ).symm.trans h₁)
  replace h₂ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (NSAverage.integrable_eq_gt_zero (X := fun a => -a) h.integrable.neg δ)).1 ((h.eq_integral_max_sub δ).symm.trans h₂)
  have bound : ∫ a, a ^ 2 ∂μ ≤ ∫ _, δ ^ 2 ∂μ := by
    refine integral_mono_ae h.integrable_eq_gt_pow3 (integrable_const _) ?_
    filter_upwards [h₁, h₂] with a up down
    have up : a - δ ≤ 0 := max_eq_right_iff.1 up
    have down : -a - δ ≤ 0 := max_eq_right_iff.1 down
    exact sq_le_sq' (by linarith) (by linarith)
  rw [integral_const, h.real_univ_eq, ← h.sqrtMul_pow_eq_integral_pow, smul_eq_mul] at bound
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt zero_le56, mul_comm]

end PosPath
end CoreLib
