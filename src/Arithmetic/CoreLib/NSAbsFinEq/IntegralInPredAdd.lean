module

public import Arithmetic.CoreLib.NSAbsFinEq.PredStepEqLe
public import Arithmetic.CoreLib.NSAbsFinEq.TendstoEqGtSumPrimesLogMul
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInAux

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace CoreLib.NSAbsFinEq.zero2
open MetricCone RFiltration

section Shift
variable {L : Type*} [ValLattice L] (a : ℝ) (k : ℝ≥0) (y : RFiltration L)

def shift : ℤ := ⌊(mid a k y).average⌋

def midAuxSub : RFiltration L := (mid a k y).aux30 (-shift a k y : ℤ)

def predAuxShift : RFiltration L := (Pred41 a k y).aux30 (shift a k y)

theorem predAux_midAux_eq : predAuxShift a k y ⊞₂ midAuxSub a k y = y := by
  rw [predAuxShift, midAuxSub, aux_eq_aux6, eq70, aux_eq_aux6, eq70, pred_mid_eq, aux_eq_aux_add]
  simp

theorem stepLe_predAux_midAux : StepLeStep (predAuxShift a k y) (midAuxSub a k y) :=
  (stepEq_pred.aux30 _).stepLe (stepEq_mid.aux30 _)

variable (hm : CoreLib.totalOf L = 1)
include hm

theorem abs_midAux_average_abs : |(midAuxSub a k y).average| ≤ 1 := by
  rw [midAuxSub, aux_average_eq_average, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).average, Int.lt_floor_add_one (mid a k y).average]

theorem abs_shift_abs_le : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (NSAbsDivLam.aux346 hm (mid2 (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).average, Int.lt_floor_add_one (mid a k y).average]

theorem midAux_mul_add_one : (midAuxSub a k y).Eq5 (2 * k + 1) :=
  (aux_add mid2 (by simpa only [Int.cast_neg, abs_neg] using abs_shift_abs_le a k y hm)).mono
    (by linarith)

theorem add_mul_add_one_and_dist_predAux {v : RFiltration L} {r : ℝ} (h : v.Eq5 r) :
    ∃ w : RFiltration L, w.Eq5 (r + (2 * k + 1)) ∧ dist (predAuxShift a k y) w ≤ dist y v :=
  ⟨(Pred41 a k v).aux30 (shift a k y), (aux_add (pred_add h) (abs_shift_abs_le a k y hm)).mono (by linarith),
    (dist_aux_eq_dist2 _ _ _).trans_le (dist_pred_le_dist y v)⟩

theorem dist_midAux_average_smul {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (midAuxSub a k y).average2 (t • indic (y.step j)).average2 ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have field147 : dist (mid a k y) (k • indic (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (dist_mid_smul_indic (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : MetricCone.nrm (indic (y.step j)) ≤ 1 :=
    (sq_le_one_iff₀ (zero_le_nrm _)).1 ((nrm_indic_pow_eq _).trans_le ((le_totalOf2 _).trans_eq hm))
  have fn201 : dist (k • indic (y.step j)) (t • indic (y.step j)) ≤ |(k : ℝ) - t| :=
    (geZeroDist k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [midAuxSub, aux_average_eq_average2 hm]
  exact (dist_average_le_dist_average hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add field147 fn201))
end Shift

section Struct36
variable {K : Type} [Field K] {M : FinSystem.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

private theorem le_iff_le6 (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le

theorem integralIn_mid (h : ProjLine.IntegralIn y ρ) : ProjLine.IntegralIn (mid a k y) k := by
  refine .aux406 (fun c => ?_) mid2
  have low := le_iff_le6 c 0
  have high := le_iff_le6 c k
  push_cast at low high
  simp only [mid_step_eq_le, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem integralIn_pred_add (h : ProjLine.IntegralIn y ρ) : ProjLine.IntegralIn (Pred41 a k y) (ρ + k) := by
  refine .aux406 (fun c => ?_) ((pred_add h.aux241).mono (by simp))
  simp only [pred_step_eq_le, NNReal.coe_natCast, le_iff_le6, ← h.1 c]
  rw [h.1 (c + k), Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

private theorem shift_natAbs_le_one (hm : CoreLib.totalOf (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := abs_shift_abs_le a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this

theorem integralIn_midAux_mul_add (hm : CoreLib.totalOf (M.Sub Unit) = 1) (h : ProjLine.IntegralIn y ρ) : ProjLine.IntegralIn (midAuxSub a k y) (2 * k + 1) :=
  ((integralIn_mid a k h).aux30 _).aux217 (by have := shift_natAbs_le_one a k hm y; omega)

theorem integralIn_predAux_add_mul (hm : CoreLib.totalOf (M.Sub Unit) = 1) (h : ProjLine.IntegralIn y ρ) :
    ProjLine.IntegralIn (predAuxShift a k y) (ρ + (2 * k + 1)) :=
  ((integralIn_pred_add a k h).aux30 _).aux217 (by have := shift_natAbs_le_one a k hm y; omega)
end Struct36

section NSAbsFinEq
variable {R : UltrafilterFilterLeAtTopImp} {S : ImpImp5 R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem rangeStep_midAux (h : S.A.RangeStepFinite y) : S.A.RangeStepFinite (midAuxSub a k y) := h.aux119 (stepEq_mid.aux30 _)

theorem rangeStep_predAux (h : S.A.RangeStepFinite y) : S.A.RangeStepFinite (predAuxShift a k y) := h.aux119 (stepEq_pred.aux30 _)

theorem predAux_add_midAux_eq (h : ProjLine.IntegralIn y ρ) : S.d.D (predAuxShift a k y) + S.d.D (midAuxSub a k y) = S.d.D y := by
  have x2 := integralIn_predAux_add_mul a k (NSAbsDivLam.totalOf_eq_one S.A) h
  have x3 := integralIn_midAux_mul_add a k (NSAbsDivLam.totalOf_eq_one S.A) h
  obtain ⟨fn225, sum⟩ := ImpImp5.integralIn_add_and_sum x2 x3 (stepLe_predAux_midAux _ _ y) S.d.deg
  rw [← fn225.integral_eq _ S.d.deg_bot_sub_eq_zero S.d.deg_top_sub_eq_zero, ← x2.integral_eq _ S.d.deg_bot_sub_eq_zero S.d.deg_top_sub_eq_zero,
    ← x3.integral_eq _ S.d.deg_bot_sub_eq_zero S.d.deg_top_sub_eq_zero, predAux_midAux_eq] at sum
  simp only [DegreeFn.D, sum, neg_add]

theorem lt_and_le_add (fin : S.A.RangeStepFinite y) (h : ProjLine.IntegralIn y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (midAuxSub a k y) := by
  obtain ⟨j, hj, x2⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • indic (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.indic_eq_sub_deg, ← NNReal.coe_natCast, ← S.d.smul_eq_mul2 _ 0, aux_zero_eq2]
  rw [← flat, midAuxSub, NSAbsDivLam.aux_eq9]
  refine neg_le_neg (integral_mono (S.d.integrable_eq_gt_deg (fin.aux119 stepEq_mid))
    (S.d.integrable_eq_gt_deg ((GlobalSystem.RangeStepFinite.indic (fin.2 _)).smul _)) fun c => ?_)
  simp only [mid_step_eq_le, smul_indic_step_eq, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine x2 _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end NSAbsFinEq

end CoreLib.NSAbsFinEq.zero2
