module

public import Arithmetic.CoreLib.RFiltration.IntegrableEqGtStepSubLtZero

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace CoreLib
namespace RFiltration
open ModularVal
variable {L : Type*} [ValLattice L] (hm : totalOf L = 1)
include hm

theorem sub_mul_rel_step (x y : RFiltration L) {a b : ℝ} (h : b ≤ a) :
    (a - b) * rel (x.step a) (y.step b) ≤ dist x y := by
  have int := integrable_eq_gt_rel x y
  calc (a - b) * rel (x.step a) (y.step b) = ∫ _ in Icc b a, rel (x.step a) (y.step b) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le h, smul_eq_mul]
    _ ≤ ∫ c in Icc b a, rel (x.step c) (y.step c) :=
        setIntegral_mono_on (integrableOn_const (by simp)) int.integrableOn measurableSet_Icc fun c hc =>
          (rel_le_rel3 _ (y.anti hc.1)).trans (rel_le_rel7 (x.anti hc.2) _)
    _ ≤ ∫ c, rel (x.step c) (y.step c) := setIntegral_le_integral int (.of_forall fun c => zero_le_rel _ _)
    _ ≤ dist x y := integral_rel_step_le hm x y

variable {I : Type*} {l : Filter I} {x : I → RFiltration L} {y : RFiltration L} (h : Tendsto x l (𝓝 y))
include h

theorem tendsto_eq_gt_rel_step_zero {a b : ℝ} (lt : b < a) :
    Tendsto (fun i => rel ((x i).step a) (y.step b)) l (𝓝 0) ∧
      Tendsto (fun i => rel (y.step a) ((x i).step b)) l (𝓝 0) := by
  have lim : Tendsto (fun i => dist (x i) y / (a - b)) l (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 h).div_const (a - b)
  refine ⟨squeeze_zero (fun _ => zero_le_rel _ _) (fun i => ?_) lim,
    squeeze_zero (fun _ => zero_le_rel _ _) (fun i => ?_) lim⟩
  · exact (le_div_iff₀' (sub_pos.2 lt)).2 (sub_mul_rel_step hm _ _ lt.le)
  · exact (le_div_iff₀' (sub_pos.2 lt)).2 (dist_comm y (x i) ▸ sub_mul_rel_step hm _ _ lt.le)

theorem step_eq [l.NeBot] {G : ℝ → ℝ} (cont : Continuous G)
    (lim : ∀ b, Tendsto (fun i => val ((x i).step b)) l (𝓝 (G b))) (b : ℝ) : val (y.step b) = G b := by
  have sub : ∀ U V : L, val U ≤ val V + rel U V := fun U V => by linarith [sub_eq_rel_sub U V, zero_le_rel V U]
  refine le_antisymm (ge_of_tendsto ((cont.tendsto b).mono_left (nhdsWithin_le_nhds (s := Iio b))) ?_)
    (le_of_tendsto ((cont.tendsto b).mono_left (nhdsWithin_le_nhds (s := Ioi b))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    simpa using ge_of_tendsto' ((lim c).add (tendsto_eq_gt_rel_step_zero hm h hc).2) fun i => sub _ _
  · filter_upwards [self_mem_nhdsWithin] with c hc
    simpa using le_of_tendsto_of_tendsto' (lim c) ((tendsto_eq_gt_rel_step_zero hm h hc).1.const_add _) fun i => sub _ _

theorem tendsto_eq_gt_spread {b : ℝ} (cont : ContinuousAt (fun c => val (y.step c)) b) :
    Tendsto (fun i => spread ((x i).step b) (y.step b)) l (𝓝 0) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel (y.step c) (y.step a) = val (y.step c) - val (y.step a) := fun le => by
    rw [rel, inf_eq_right.2 (y.anti le)]
  simp only [spread_eq_rel_add]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (zero_le_rel _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (zero_le_rel _ _), fun ε hε => ?_⟩)
  · obtain ⟨c, imp2, lt⟩ := (((cont.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio b))).exists
    filter_upwards [(tendsto_eq_gt_rel_step_zero hm h lt).1.eventually_lt_const (sub_pos.2 imp2)] with i hi
    linarith [rel_le_rel_add_rel ((x i).step b) (y.step c) (y.step b), drop (le_of_lt lt)]
  · obtain ⟨c, imp2, lt⟩ := (((cont.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi b))).exists
    filter_upwards [(tendsto_eq_gt_rel_step_zero hm h lt).2.eventually_lt_const (sub_pos.2 imp2)] with i hi
    linarith [rel_le_rel_add_rel (y.step b) (y.step c) ((x i).step b), drop (le_of_lt lt)]

end RFiltration
end CoreLib
