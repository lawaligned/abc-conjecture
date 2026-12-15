module

public import Arithmetic.CoreLib.Closed2VarPathImp.MemAndRangeEqGt
import Arithmetic.CoreLib.IntegrableEqGtGaussianReal
import Arithmetic.CoreLib.NSAlongLe.AntitoneEqGtLt
import Arithmetic.CoreLib.NSAlongLe.AlongLe
import Arithmetic.CoreLib.NSAddEqAdd.RelEqOfRealSub
import Arithmetic.CoreLib.NSAlongEqGt.FromColsOneEqGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace CoreLib
open NSAlongLe Closed2

theorem NSAlongLe.integrable_eq_gt_sub_zero (d β : ℝ) :
    Integrable fun b => gaussianRealZeroOneRealAbs d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have box : Integrable ((Set.Icc (-|β|) |β|).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have steps : Integrable fun b => (if b - β < 0 then (1 : ℝ) else 0) - if b < 0 then (1 : ℝ) else 0 := by
    refine box.mono' (Measurable.sub
      (Antitone.measurable fun _ _ h => antitone_eq_gt_lt zero_le_one (sub_le_sub_right h β))
      (antitone_eq_gt_lt zero_le_one).measurable).aestronglyMeasurable (.of_forall fun b => ?_)
    have h₁ := le_abs_self β
    have h₂ := neg_abs_le β
    by_cases hb : b ∈ Set.Icc (-|β|) |β|
    · rw [Set.indicator_of_mem hb]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hb]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
      split_ifs <;> simp <;> rcases hb with hb | hb <;> linarith
  simpa only [Pi.add_def, sub_add_sub_cancel] using ((integrable_eq_gt_gaussianReal d).comp_sub_right β).add steps

variable {N : Type} [Alphabet N] [DecidableEq N] {Q : VarPath N → Prop} {f : ImpImpImpStructure N}

namespace Closed2VarPathImp
variable (R : Closed2VarPathImp Q f) (hQ : PlusImpIsTame Q) (hf : Struct52 Q f) (hp : FinsetVarPathImpTameAndImp Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : ImpImp4 N ρ κ} (hs : s.AndAnd Q)
include hQ hf hp hs

theorem eqGt_mem (b : ℝ) : R.eqGtSub2 s b ∈ R.T.C ρ := mem60 _ fun i => (R.memAnd4 hQ hf hp (hs.1 i) _).1.1

theorem eqGt_le_pow (b : ℝ) : R.eqGtSub2 s b ≤ R.T.o.pow ρ := le_pow24 fun i => (R.memAnd4 hQ hf hp (hs.1 i) _).1

theorem antitone_eqGt2 : Antitone (R.eqGtSub2 s) := fun _ _ h =>
  NSAlongEqGt.le230 _ fun i => R.antitone6 hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem eqGt_rescaleBy_eq_eqGt {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.eqGtSub2 (s.rescaleBy ξ) b = R.eqGtSub2 s (b / ξ) := by
  refine congrArg (LatticeSystem.Sub.fn46 s.v) (funext fun i => ?_)
  rw [← R.rescaleBy_mul_eq2 hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']
  rfl

theorem integrable_eq_gt_sub_lt_zero_card {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.fn87 (R.eqGtSub2 s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.fn262 (R.T.eq2 (R.eqGtSub2 s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  have pure := fun i b => (R.memAnd4 hQ hf hp (hs.1 i) b).1
  have rk := fun i b => (R.memAnd4 hQ hf hp (hs.1 i) b).2
  refine integrable_of_le_of_le
    (anti.measurable.sub (antitone_eq_gt_lt (Nat.cast_nonneg _)).measurable).aestronglyMeasurable
    (.of_forall fun b => ?_) (.of_forall fun b => ?_)
    (integrable_finsetSum Finset.univ fun j _ => integrable_eq_gt_sub_zero (s.x (c j)).norm (s.β (c j)))
    (integrable_finsetSum Finset.univ fun i _ => (integrable_eq_gt_sub_zero (s.x i).norm (s.β i)).abs)
  · have h := (sum_le_div (fun i => pure i (b - s.β i)) hc hφ).trans (low b)
    simp only [rk] at h
    simp only [Finset.sum_sub_distrib]
    refine sub_le_sub h (le_of_eq ?_)
    split_ifs <;> simp
  · by_cases hb : b < 0
    · simp only [hb, ite_true]
      exact (sub_nonpos.2 ((high b).trans (le_card (memAnd_and_le_and2 (R.eqGt_mem hQ hf hp hs b)
        (R.eqGt_le_pow hQ hf hp hs b)).1.2.1))).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · simp only [hb, ite_false, sub_zero]
      exact (high b).trans ((le_sum3 fun i => pure i (b - s.β i)).trans
        (Finset.sum_le_sum fun i _ => (rk i _).le.trans (le_abs_self _)))

theorem antitone_eq_gt_eqGt : Antitone fun b => R.T.eq2 (R.eqGtSub2 s b) := fun x y h =>
  le255 (R.eqGt_mem hQ hf hp hs y) (R.eqGt_mem hQ hf hp hs x) (R.eqGt_le_pow hQ hf hp hs x)
    (R.antitone_eqGt2 hQ hf hp hs h)

theorem integrable_eq_gt_eqGt_sub_lt_zero :
    Integrable fun b => R.T.fn262 (R.T.eq2 (R.eqGtSub2 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_eq_gt_sub_lt_zero_card hQ hf hp hs
    (fun x _ h => NSAddEqAdd2.le258 (memAnd_and_le_and2 (R.eqGt_mem hQ hf hp hs x) (R.eqGt_le_pow hQ hf hp hs x)).1.2.1
      (R.antitone_eq_gt_eqGt hQ hf hp hs h) zero_le_one) one_pos
    (fun b => div_le3 (R.eqGt_mem hQ hf hp hs b) (R.eqGt_le_pow hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrable_eq_gt_eqGt {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.fn87 (R.eqGtSub2 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_eq_gt_sub_lt_zero_card hQ hf hp hs
    (fun x _ h => div_le_div_of_nonneg_right
      (NSAddEqAdd2.le258 (R.eqGt_le_pow hQ hf hp hs x) (R.antitone_eqGt2 hQ hf hp hs h) hφ.le) hφ.le) hφ
    (fun _ => le_rfl) fun b => div_le3 (R.eqGt_mem hQ hf hp hs b) (R.eqGt_le_pow hQ hf hp hs b) hφ

omit hQ hf hp in
private theorem eq_gt_powerOf_sub : LatticeSystem.Sub.fn46 s.v (fun i => R.T.powerOf (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ :=
  R.T.toSubUnitFintype.mem10 (existsEq hs.2) fun i => powerOf_mem _ (R.mem63 (hs.1 i))

theorem integral_eqGt_div_sub {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.fn87 (R.eqGtSub2 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s := by
  rw [← R.value s hs]
  refine integral_div_sub_lt_zero_card_zero (R.eq_gt_powerOf_sub hs) (R.eqGt_mem hQ hf hp hs) (R.eqGt_le_pow hQ hf hp hs)
    (R.antitone_eqGt2 hQ hf hp hs) (fun b => ?_) hφ (R.integrable_eq_gt_eqGt hQ hf hp hs hφ)
  have mem := fun i b => (R.memAnd4 hQ hf hp (hs.1 i) b).1.1
  rw [eqGtSub2, powerOf_eq_gt_powerOf _ _ fun i => mem i _]
  refine NSAlongEqGt.le230 _ fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, powerOf_add_powerOf _ _ (mem i _)]
  exact (powerOf_le_powerOf_iff _ (R.T.fintypeMemPowerOf _ _ (mem i _)) (R.mem _ (hs.1 i))).2 ((R.memAnd_range_eq_gt hQ hf hp (hs.1 i)).2.1 _ ⟨_, rfl⟩)

theorem le_integral_eqGt_sub :
    f s ≤ ∫ b, (R.T.fn262 (R.T.eq2 (R.eqGtSub2 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have sat := fun b => memAnd_and_le_and2 (R.eqGt_mem hQ hf hp hs b) (R.eqGt_le_pow hQ hf hp hs b)
  have mem := fun i b => (R.memAnd4 hQ hf hp (hs.1 i) b).1.1
  obtain ⟨n, hn, sup, fn269⟩ := memAnd_range_eq_gt_powerOf_sub_and (fun b => (sat b).1) (R.antitone_eq_gt_eqGt hQ hf hp hs)
    (R.integrable_eq_gt_eqGt_sub_lt_zero hQ hf hp hs)
  rw [← R.value s hs, ← fn269]
  refine NSAddEqAdd2.le215 hn (R.eq_gt_powerOf_sub hs) (Finset.sup_le fun i _ => ?_)
  have hU := R.mem _ (hs.1 i)
  have hn' := R.T.fintypeMemPowerOf (s.β i) n sup.1
  have le : (R.U (s.x i)).along (fun j => s.v j i) ≤ R.T.powerOf (s.β i) n := by
    refine along_le (mem i) (R.memAnd_range_eq_gt hQ hf hp (hs.1 i)) _ hn' fun b => ?_
    have col : (R.fn201 (s.x i) b).along (fun j => s.v j i) ≤ R.T.eq2 (R.eqGtSub2 s (b + s.β i)) := by
      refine le_trans ?_ (sat _).2.1
      simpa only [add_sub_cancel_right, eqGtSub2] using
        NSAlongEqGt.along_eq_gt_le s.v (fun i' => R.fn201 (s.x i') (b + s.β i - s.β i')) i
    refine ((powerOf_le_powerOf_iff _ (R.T.fintypeMatrixMemMapMem _ _ (mem i b)) (sat _).1.1).2 col).trans ?_
    rw [show -b = s.β i + -(b + s.β i) by ring, powerOf_add_powerOf _ _ (sat _).1.1]
    exact (powerOf_le_powerOf_iff _ (R.T.fintypeMemPowerOf _ _ (sat _).1.1) sup.1).2 (sup.2.1 _ ⟨_, rfl⟩)
  have fn128 := (powerOf_le_powerOf_iff (-s.β i) (R.T.fintypeMatrixMemMapMem _ _ hU) hn').2 le
  rw [← powerOf_add_powerOf _ _ sup.1, neg_add_cancel, powerOf_zero_eq2 sup.1] at fn128
  exact (powerOf_along_eq_powerOf_along _ _ hU).ge.trans fn128
end Closed2VarPathImp

end CoreLib
