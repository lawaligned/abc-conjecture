module

public import Arithmetic.CoreLib.FieldSystem.FieldSystem
public import Arithmetic.CoreLib.ImpMonotoneLe.Nonempty
public import Arithmetic.CoreLib.Closed.EqCastMatEqGt
public import Arithmetic.CoreLib.Closed.LimUnderAtTopEqGtPow
import Arithmetic.CoreLib.Closed.LimUnderInclOfStep

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

theorem Closed2.of_exists_rFiltration (T : Closed2) {𝔏 : Type} [ValLattice 𝔏] (hm : totalOf 𝔏 = 1) (inclOf : 𝔏 →o T.toLatticeSystem.Sub Unit)
    (pure : ∀ S, T.MemAndLe (inclOf S)) (inclOfEq : ∀ S, T.fn262 (inclOf S) = val S) :
    ∃ rFiltrationImp : RFiltration 𝔏 → T.toSubUnitFintype.X, Continuous rFiltrationImp ∧ ∀ y : RFiltration 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.powerOf (-β) (inclOf (y.step β))) (rFiltrationImp y).pt.1 :=
  Closed2.TotalOfEqOne.of_exists_rFiltration ⟨hm, inclOf, pure, inclOfEq⟩

structure Place2 (𝔏 : Type) [ValLattice 𝔏] where
  T : Closed2
  totalOf_eq_one : totalOf 𝔏 = 1
  inclOf : 𝔏 →o T.toLatticeSystem.Sub Unit
  pure : ∀ S, T.MemAndLe (inclOf S)
  inclOfEq : ∀ S, T.fn262 (inclOf S) = val S
  B : Set T.toSubUnitFintype.X
  isClosedConvex : IsClosedConvex B
  rFiltrationImp : RFiltration 𝔏 → T.toSubUnitFintype.X
  mem5 : ∀ y, rFiltrationImp y ∈ B
  continuous2 : Continuous rFiltrationImp
  rFiltrationRangeStep : ∀ y : RFiltration 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.powerOf (-β) (inclOf (y.step β))) (rFiltrationImp y).pt.1

namespace Place2
variable {𝔏 : Type} [ValLattice 𝔏] (v : Place2 𝔏)
def fn269 (n : v.T.toSubUnitFintype.X) : ℝ := v.T.toSubUnitFintype.fn269 n.pt.1
def eq55 (y : RFiltration 𝔏) : v.T.toSubUnitFintype.X := v.rFiltrationImp y.average2
def b (y : RFiltration 𝔏) (n : v.T.toSubUnitFintype.X) : ℝ := field5 (fun ξ : ℝ≥0 => v.eq55 (ξ • y)) n
def eqInclOfEq (T : Closed2) (hm : totalOf 𝔏 = 1) (inclOf : 𝔏 →o T.toLatticeSystem.Sub Unit)
    (pure : ∀ S, T.MemAndLe (inclOf S)) (inclOfEq : ∀ S, T.fn262 (inclOf S) = val S) : Place2 𝔏 where
  T := T
  totalOf_eq_one := hm
  inclOf := inclOf
  pure := pure
  inclOfEq := inclOfEq
  B := Set.univ
  isClosedConvex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨PosPath.o, trivial⟩⟩
  rFiltrationImp := (T.of_exists_rFiltration hm inclOf pure inclOfEq).choose
  mem5 _ := trivial
  continuous2 := (T.of_exists_rFiltration hm inclOf pure inclOfEq).choose_spec.1
  rFiltrationRangeStep := (T.of_exists_rFiltration hm inclOf pure inclOfEq).choose_spec.2

open Closed2.TotalOfEqOne
private def pre : v.T.TotalOfEqOne 𝔏 := ⟨v.totalOf_eq_one, v.inclOf, v.pure, v.inclOfEq⟩
private theorem rangeEq_step_rFiltration_one {y : RFiltration 𝔏} (hy : (Set.range y.step).Finite) : v.pre.RangeEqGtPowerOf y.step (v.rFiltrationImp y).pt.1 :=
  v.rFiltrationRangeStep y hy
private theorem eq474 {Y : Type} [MetricSpace Y] {f g : RFiltration 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : RFiltration 𝔏, (Set.range y.step).Finite → f y = g y) (y : RFiltration 𝔏) : f y = g y :=
  congrFun (hf.ext_on RFiltration.dense_rFiltration_abs_range_step_finite hg h) y

theorem inclOf_top_eq : v.inclOf ⊤ = v.T.o := v.pre.inclOf_top_eq
theorem inclOf_bot_eq_bot : v.inclOf ⊥ = ⊥ := v.pre.inclOf_bot_eq_bot
theorem lipschitzWith_one_rFiltration : LipschitzWith 1 v.rFiltrationImp := by
  refine LipschitzWith.mk_one fun y y' => ?_
  have closed : IsClosed {p : RFiltration 𝔏 × RFiltration 𝔏 | dist (v.rFiltrationImp p.1) (v.rFiltrationImp p.2) ≤ dist p.1 p.2} :=
    isClosed_le ((v.continuous2.comp continuous_fst).dist (v.continuous2.comp continuous_snd)) continuous_dist
  refine closure_minimal (fun p hp => ?_) closed (RFiltration.dense_rFiltration_abs_range_step_finite.prod RFiltration.dense_rFiltration_abs_range_step_finite (y, y'))
  exact (v.rangeEq_step_rFiltration_one hp.1).dist_le4 (v.rangeEq_step_rFiltration_one hp.2) (RFiltration.struct_step hp.1) (RFiltration.struct_step hp.2)
theorem rFiltration_eq_average (y : RFiltration 𝔏) : v.fn269 (v.rFiltrationImp y) = y.average :=
  eq474 (PosPath.continuous_posPath_imp.comp v.continuous2) RFiltration.continuous_average_rFiltration_imp (fun _ hz =>
    ((v.rangeEq_step_rFiltration_one hz).fn269 (RFiltration.struct_step hz)).trans (RFiltration.struct_step hz).average_eq2.symm) y
theorem rFiltration_aux_one_eq (y : RFiltration 𝔏) (c : ℝ) : (v.rFiltrationImp (y.aux30 c)).pt.1 = v.T.powerOf (-c) (v.rFiltrationImp y).pt.1 := by
  have iso : Isometry (PosPath.shift c : v.T.toSubUnitFintype.X → _) := Isometry.of_dist_eq (PosPath.dist_shift_eq_dist c)
  have e : v.rFiltrationImp (y.aux30 c) = (v.rFiltrationImp y).shift c := by
    refine eq474 (v.continuous2.comp (RFiltration.isometry_rFiltration_eq_gt c).continuous) (iso.continuous.comp v.continuous2)
      (fun z hz => eq383 ?_) y
    exact ((v.rangeEq_step_rFiltration_one (RFiltration.range_aux_step_finite2 hz c)).unique ((v.rangeEq_step_rFiltration_one hz).powerOf (RFiltration.struct_step hz) c)).trans
      (shift_one_eq_powerOf c _).symm
  rw [e, PosPath.shift_eq2, shift_one_eq_powerOf]
theorem one_eq_powerOf_average (y : RFiltration 𝔏) : (v.eq55 y).pt.1 = v.T.powerOf y.average (v.rFiltrationImp y).pt.1 := by
  rw [eq55, RFiltration.average2, rFiltration_aux_one_eq, neg_neg]
private theorem rFiltration_zero_eq : v.rFiltrationImp 0 = PosPath.o :=
  eq383 (((v.rangeEq_step_rFiltration_one RFiltration.finite3).unique rangeEq_zero2).trans one_eq14.symm)
theorem zero_eq15 : v.eq55 0 = PosPath.o := by rw [eq55, RFiltration.zero_rFiltration_average_eq, rFiltration_zero_eq]
theorem mem6 (y : RFiltration 𝔏) : v.eq55 y ∈ v.B := v.mem5 _
theorem eq_zero109 : v.fn269 PosPath.o = 0 := v.T.toSubUnitFintype.eq_zero109 Unit

private theorem dist_rFiltration_eq_nrm (y : RFiltration 𝔏) : dist (v.rFiltrationImp y) PosPath.o = nrm y :=
  eq474 (v.continuous2.dist continuous_const) (continuous_id.dist continuous_const)
    (fun _ hz => (v.rangeEq_step_rFiltration_one hz).dist_eq_nrm (RFiltration.struct_step hz)) y
private theorem distEq_ge_zero_eq (y : RFiltration 𝔏) : DistEqMul (fun ξ : ℝ≥0 => v.rFiltrationImp (ξ • y)) (nrm y) := fun s t => by
  refine le_antisymm ((v.lipschitzWith_one_rFiltration.dist_le_mul _ _).trans_eq ?_) ?_
  · rw [NNReal.coe_one, one_mul, distEq_ge_zero_eq_gt_smul_nrm y s t]
  · have := abs_dist_sub_le (v.rFiltrationImp (s • y)) (v.rFiltrationImp (t • y)) PosPath.o
    rwa [dist_rFiltration_eq_nrm, dist_rFiltration_eq_nrm, nrm_smul_eq_mul_nrm, nrm_smul_eq_mul_nrm, ← sub_mul, abs_mul, abs_of_nonneg (zero_le_nrm y),
      mul_comm] at this
private theorem smul_eq_smul39 (ξ : ℝ≥0) (y : RFiltration 𝔏) : v.eq55 (ξ • y) = v.rFiltrationImp (ξ • y.average2) := by rw [eq55, RFiltration.smul_average_eq_smul]
private theorem distEq_ge_zero_eq2 (y : RFiltration 𝔏) : DistEqMul (fun ξ : ℝ≥0 => v.eq55 (ξ • y)) (nrm y.average2) := by
  simp only [smul_eq_smul39]
  exact v.distEq_ge_zero_eq y.average2
private theorem zero_ge_zero_smul_eq (y : RFiltration 𝔏) : v.eq55 ((0 : ℝ≥0) • y) = PosPath.o := by rw [MetricCone.zero_ge_zero_smul, zero_eq15]

theorem eq_integral_limUnder_inclOf (y : RFiltration 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.fn269 n = 0) :
    v.b y n = ∫ β, v.T.limUnderAtTopEqGtPow (v.inclOf (y.step β)) n.pt.1 := by
  have hy' : (Set.range y.average2.step).Finite := RFiltration.range_aux_step_finite2 hy _
  rw [b, field_eq_integral_limUnder_one (P := v.pre) hy' (fun ξ => ?_) (v.distEq_ge_zero_eq2 y) (v.zero_ge_zero_smul_eq y),
    ← integral_sub_right_eq_self (fun β => v.T.limUnderAtTopEqGtPow (v.inclOf (y.step β)) n.pt.1) (-y.average)]
  · refine integral_congr_ae (.of_forall fun β => ?_)
    rw [limUnderInclOfStep, show v.T.toSubUnitFintype.fn269 n.pt.1 = 0 from h0, ite_self, sub_zero]
    rfl
  · rw [smul_eq_smul39]
    exact v.rangeEq_step_rFiltration_one (RFiltration.range_smul_step_finite hy' ξ)
theorem of_dist_le (y y' : RFiltration 𝔏) : dist (v.eq55 y) (v.eq55 y') ≤ dist y.average2 y'.average2 ∧ v.fn269 (v.eq55 y) = 0 ∧
    DistEqMul (fun ξ : ℝ≥0 => v.eq55 (ξ • y)) (nrm y.average2) ∧ v.eq55 ((0 : ℝ≥0) • y) = PosPath.o ∧
    ∀ n n', v.fn269 n = 0 → v.fn269 n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.average2 y'.average2 * dist n n' := by
  refine ⟨by simpa [eq55] using v.lipschitzWith_one_rFiltration.dist_le_mul y.average2 y'.average2, by rw [eq55, rFiltration_eq_average, RFiltration.average_eq_zero5 v.totalOf_eq_one],
    v.distEq_ge_zero_eq2 y, v.zero_ge_zero_smul_eq y, fun n n' _ _ => ?_⟩
  refine (v.distEq_ge_zero_eq2 y).abs_field_sub_field_sub_field_sub (v.distEq_ge_zero_eq2 y') (fun t => ?_) n n'
  refine (v.lipschitzWith_one_rFiltration.dist_le_mul _ _).trans_eq ?_
  rw [RFiltration.smul_average_eq_smul, RFiltration.smul_average_eq_smul, MetricCone.dist_smul_eq_mul_dist, NNReal.coe_one, one_mul, mul_comm]
theorem eq_zero91 (y : RFiltration 𝔏) : v.b y PosPath.o = 0 := by
  rw [← v.zero_ge_zero_smul_eq y]
  exact zero_eq_zero22 fun ξ : ℝ≥0 => v.eq55 (ξ • y)
theorem smulEq (ξ : ℝ≥0) (c : ℝ) (y : RFiltration 𝔏) (n) : v.b ((ξ • y).aux30 c) n = ξ * v.b y n := by
  have e : (fun t : ℝ≥0 => v.eq55 (t • (ξ • y).aux30 c)) = fun t : ℝ≥0 => v.eq55 ((t * ξ) • y) := funext fun t => by
    rw [v.smul_eq_smul39 t, v.smul_eq_smul39 (t * ξ), RFiltration.aux_average_eq_average2 v.totalOf_eq_one, RFiltration.smul_average_eq_smul ξ, mul_smul t ξ]
  rw [b, e]
  exact (v.distEq_ge_zero_eq2 y).field_eq_gt_mul ξ n
theorem memIcc (y : RFiltration 𝔏) : MemIccZeroOneSub (v.b y) := fun n n' t ht => by
  simp only [b]
  exact memIcc3 (v.distEq_ge_zero_eq2 y) n n' t ht
theorem abs_le_mul_dist (y : RFiltration 𝔏) (n) : |v.b y n| ≤ nrm y.average2 * dist n PosPath.o := by
  have := (v.distEq_ge_zero_eq2 y).abs_field_sub_field n PosPath.o
  rwa [show field5 (fun ξ : ℝ≥0 => v.eq55 (ξ • y)) PosPath.o = 0 from v.eq_zero91 y, sub_zero] at this
theorem dist_eq_nrm_average (y : RFiltration 𝔏) : dist (v.eq55 y) PosPath.o = nrm y.average2 := v.dist_rFiltration_eq_nrm y.average2
theorem isClosedConvex_abs_eq : IsClosedConvex {n ∈ v.B | v.fn269 n = 0} :=
  v.isClosedConvex.inter2 (PosPath.isClosedConvex_abs_eq ⟨PosPath.o, v.eq_zero109⟩) ⟨v.eq55 0, v.mem6 0, v.zero_eq15 ▸ v.eq_zero109⟩
theorem dist_pow_le_dist_of_inner__average (y z : RFiltration 𝔏) : inner_ y.average2 z.average2 ≤ v.b y (v.eq55 z) ∧ ∀ n, v.fn269 n = 0 →
    dist n (v.eq55 y) ^ 2 ≤ dist n PosPath.o ^ 2 + nrm y.average2 ^ 2 - 2 * v.b y n := by
  constructor
  · rw [← eq_smul_eq]
    refine le_of_tendsto_of_tendsto' ((distEq_ge_zero_eq_gt_smul_nrm y.average2).tendsto_distZero_atTop_field z.average2) ((v.distEq_ge_zero_eq2 y).tendsto_distZero_atTop_field (v.eq55 z))
      fun t => ?_
    have short : dist (v.eq55 z) (v.eq55 (t • y)) ≤ dist z.average2 (t • y.average2) := RFiltration.smul_average_eq_smul t y ▸ (v.of_dist_le z (t • y)).1
    rw [distZeroPow, distZeroPow, (distEq_ge_zero_eq_gt_smul_nrm y.average2).dist3, (v.distEq_ge_zero_eq2 y).dist3]
    gcongr
  · intro n _
    have := (v.distEq_ge_zero_eq2 y).dist_one_pow_le n
    rwa [one_smul, zero_ge_zero_smul_eq] at this
theorem eq_and_eq12 (g : v.T.toSubUnitFintype.X → v.T.toSubUnitFintype.X) (hg : Isometry g) (γ : RFiltration 𝔏 → RFiltration 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.average2 = (γ y).average2)
    (h : ∀ y, (Set.range y.step).Finite → v.rFiltrationImp (γ y) = g (v.rFiltrationImp y)) (y : RFiltration 𝔏) (n) :
    v.eq55 (γ y) = g (v.eq55 y) ∧ v.b (γ y) (g n) = v.b y n := by
  have h6 : ∀ z, v.eq55 (γ z) = g (v.eq55 z) := fun z => by
    rw [eq55, ← hc]
    exact eq474 (v.continuous2.comp hγ) (hg.continuous.comp v.continuous2) h z.average2
  refine ⟨h6 y, ?_⟩
  simp only [b, ← hs, h6]
  exact field_eq_gt_eq hg _ n
end Place2

end CoreLib
