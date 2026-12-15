module

public import Arithmetic.CoreLib.RFiltration.DistIndicEqSqrt

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.RFiltration.NSAbsZeroAbs
open MetricCone
variable {L : Type*} [ValLattice L]

section Sec96
variable {L' : Type*} [ValLattice L'] (f : L →o L') (fn94 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include fn94 in
private theorem le157 (S T : L) : val (S ⊓ T) ≤ val (f S ⊓ f T) :=
  (fn94 _).ge.trans (le79 (f.mono.map_inf_le S T))

include fn94 in
private theorem le_le3 (S : L) (y : RFiltration L) (b : ℝ) : val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  rw [fn94 S]
  exact sub_le_sub_right (le157 f fn94 _ _) _

private theorem inner__indic_le_inner__indic2 (S : L) (y : RFiltration L) : inner_ (indic S) y ≤ inner_ (indic (f S)) (pushforward f fn94 ht y) := by
  rw [inner__indic_eq_integral_step_sub_le, inner__indic_eq_integral_step_sub_le]
  exact integral_mono (integrable_eq_gt_step_sub_le_zero2 _ _) (integrable_eq_gt_step_sub_le_zero2 _ _) (le_le3 f fn94 S y)

private theorem inner__indic_step_sub (x y : RFiltration L) (a : ℝ) : inner_ (indic (x.step a)) y - (if a ≤ 0 then y.average else 0) ≤
    inner_ (indic (f (x.step a))) (pushforward f fn94 ht y) - if a ≤ 0 then (pushforward f fn94 ht y).average else 0 := by
  rw [pushforward_average_eq_average]
  exact sub_le_sub_right (inner__indic_le_inner__indic2 f fn94 ht _ y) _

theorem inner__le_inner__pushforward_and_nrm (x y : RFiltration L) :
    inner_ x y ≤ inner_ (pushforward f fn94 ht x) (pushforward f fn94 ht y) ∧ nrm (pushforward f fn94 ht x) = nrm x := by
  refine ⟨?_, (sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 (by rw [nrm_pow_eq_integral, nrm_pow_eq_integral, pushforward_lawOn_eq_lawOn])⟩
  rw [inner__eq_inner__indic_step_sub, inner__eq_inner__indic_step_sub]
  exact integral_mono (integrable_eq_gt3 _ _) (integrable_eq_gt3 _ _) (inner__indic_step_sub f fn94 ht x y)

private theorem step_eq_step8 {S : L} {y : RFiltration L} (h : inner_ (indic (f S)) (pushforward f fn94 ht y) ≤ inner_ (indic S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [inner__indic_eq_integral_step_sub_le, inner__indic_eq_integral_step_sub_le] at h
  have ae := eq_volume2 (integrable_eq_gt_step_sub_le_zero2 S y) (integrable_eq_gt_step_sub_le_zero2 (f S) (pushforward f fn94 ht y))
    (.of_forall (le_le3 f fn94 S y)) h
  refine eq188 (ae.mono fun c hc => ?_) (tendsto_eq_gt_step2 S y b)
    (tendsto_eq_gt_step2 (f S) (pushforward f fn94 ht y) b)
  simpa only [fn94 S, sub_left_inj] using hc

theorem joint_pushforward_eq_joint {x y : RFiltration L} (h : inner_ (pushforward f fn94 ht x) (pushforward f fn94 ht y) ≤ inner_ x y) :
    joint (pushforward f fn94 ht x) (pushforward f fn94 ht y) = joint x y := by
  rw [inner__eq_inner__indic_step_sub, inner__eq_inner__indic_step_sub] at h
  have ae := eq_volume2 (integrable_eq_gt3 x y) (integrable_eq_gt3 (pushforward f fn94 ht x) (pushforward f fn94 ht y))
    (.of_forall (inner__indic_step_sub f fn94 ht x y)) h
  refine joint_eq _ _ fun a b => ?_
  rw [joint_real_ici_eq_step]
  refine step_eq_step8 f fn94 ht (eq188 (ae.mono fun c hc => ?_) (tendsto_eq_gt_inner__indic_step_lt x y a)
    (tendsto_eq_gt_inner__indic_step_lt (pushforward f fn94 ht x) (pushforward f fn94 ht y) a)).ge b
  simpa only [pushforward_average_eq_average, sub_left_inj] using hc

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include fn94 hi in
private theorem le222 {a b : L} (h : f a ≤ f b) : a ≤ b :=
  ModularVal.le161 (by rw [ModularVal.rel, ← fn94, ← fn94 (a ⊓ b), hi, inf_eq_left.2 h, sub_self])

include hi in
theorem range_pushforward_eq_abs_step_mem_range : range (pushforward f fn94 ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩ a; exact ⟨_, rfl⟩) fun y hy => ?_
  choose s hs using hy
  have inj : Function.Injective f := fun a b e => (le222 f fn94 hi e.le).antisymm (le222 f fn94 hi e.ge)
  have anti : Antitone s := fun a b hab => le222 f fn94 hi (by rw [hs, hs]; exact y.anti hab)
  have subLe : ∀ A B : L, B ≤ A → val (f A) - val (f B) ≤ 1 * (val A - val B) :=
    fun A B _ => by rw [fn94, fn94, one_mul]
  have h6 : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, fn94]
  have totalOf_eq : totalOf L = totalOf L' := by rw [totalOf, totalOf, ← fn94, ht]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, RFiltration.ext (funext hs)⟩
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', ValLattice.iInf_eq_iInf3 f.mono subLe dir]
    simp only [hs]
  · rw [ValLattice.iSup_eq_iSup4 f.mono subLe anti.directed_le, ht]
    simpa only [hs] using y.top
  · rw [ValLattice.iInf_eq_iInf3 f.mono subLe anti.directed_ge, bot_eq_bot4 f fn94]
    simpa only [hs] using y.bot
  · simpa only [h6] using y.integrableOnEqGtMulStep
  · simpa only [h6, totalOf_eq] using y.integrableOnEqGtMulTotalOf
end Sec96

section Sec17
variable {L' : Type*} [ValLattice L'] (f : L →o L') (C : ℝ)
  (fn94 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

private theorem ofData_le_mul (x y : RFiltration L) {r : ℝ} (hr : 0 ≤ r) :
    fn87 (ofDataEqGtStepTheorem f C fn94 ht hb x) (ofDataEqGtStepTheorem f C fn94 ht hb y) r ≤ C * fn87 x y r := by
  rw [fn87, fn87, ← integral_const_mul]
  refine integral_mono (integrable_eq_gt_rel2 _ _ r hr) ((integrable_eq_gt_rel2 x y r hr).const_mul C) fun a => ?_
  exact (sub_le_sub_left (le79 (f.mono.map_inf_le _ _)) _).trans (fn94 _ _ inf_le_left)

theorem dist_ofData_le_sqrt_mul_dist (x y : RFiltration L) : dist (ofDataEqGtStepTheorem f C fn94 ht hb x) (ofDataEqGtStepTheorem f C fn94 ht hb y) ≤ √C * dist x y := by
  have pos : 0 ≤ 2 * ∫ r in Ioi (0 : ℝ), (fn87 x y r + fn87 y x r) :=
    mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg
      (integral_nonneg fun _ => ModularVal.zero_le_rel _ _) (integral_nonneg fun _ => ModularVal.zero_le_rel _ _))
  rw [dist_eq_sqrt_mul_integral_ioi_zero, dist_eq_sqrt_mul_integral_ioi_zero, ← Real.sqrt_mul' _ pos, mul_left_comm, ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on ((integrableOn_ioi_zero3 _ _).add (integrableOn_ioi_zero3 _ _))
    (((integrableOn_ioi_zero3 x y).add (integrableOn_ioi_zero3 y x)).const_mul C) measurableSet_Ioi fun r hr => ?_
  rw [mul_add]
  exact add_le_add (ofData_le_mul f C fn94 ht hb x y (le_of_lt hr)) (ofData_le_mul f C fn94 ht hb y x (le_of_lt hr))

end Sec17

end CoreLib.RFiltration.NSAbsZeroAbs
