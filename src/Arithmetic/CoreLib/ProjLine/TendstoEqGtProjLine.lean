module

public import Arithmetic.CoreLib.ProjLine.SumMemEqEqSubToReal

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
namespace NSInjInjectiveMem
open DefEqEq
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : DefEqEq Λ M}

structure Struct27 (ξ : DefEqEq Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).fn179 ≠ ∞

theorem Struct27.integralStep_eq_ofReal_integral (h : Struct27 ξ) : ξ.integralStepDef = ENNReal.ofReal (∫ a, (ξ.step a).fn179.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (RFiltration.integrable_eq_gt_step h.fin (fun x => x.fn179.toReal) (by simp [bot_pred_eq_zero]) (by simp [top_pred_eq_zero]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h.dg _), integralStepDef]

theorem Struct27.neDef (h : Struct27 ξ) : ξ.NeDefDefEq := h.integralStep_eq_ofReal_integral.trans_ne ENNReal.ofReal_ne_top

theorem Struct27.sum_eq_integralIoi_sumMem (h : Struct27 ξ) : sum3 N z ξ = RFiltration.integralIoiZeroStepAdd (sumMemEqEqSubToReal N z) ξ := by
  have bot : (Pred36.fn179 (⊥ : Pred36 Λ M)).toReal = 0 := by simp [bot_pred_eq_zero]
  have top : (Pred36.fn179 (⊤ : Pred36 Λ M)).toReal = 0 := by simp [top_pred_eq_zero]
  unfold sumMemEqEqSubToReal
  rw [RFiltration.integralIoi_eq_gt_sub_eq_integralIoi_sub h.fin (by simp [eqEq_bot_pred_eq_zero]) bot, RFiltration.integralIoi_eq_gt_sum h.fin N fun v => eqEq_bot_pred_eq_zero v (z v),
    RFiltration.integralIoi_eq_integral_step h.fin bot top, sum3, DefEqEq.fn179, h.integralStep_eq_ofReal_integral,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem struct_indic {x : Pred36 Λ M} (hx : x.fn179 ≠ ∞) : Struct27 (RFiltration.indic x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [RFiltration.indic_step_eq_le]; split_ifs <;> simp)
  dg a := by
    rw [RFiltration.indic_step_eq_le]
    split_ifs <;> simp [top_pred_eq_zero, bot_pred_eq_zero, hx]

theorem sum_indic_eq_sumMem {x : Pred36 Λ M} (hx : x.fn179 ≠ ∞) : sum3 N z (RFiltration.indic x) = sumMemEqEqSubToReal N z x := by
  rw [(struct_indic hx).sum_eq_integralIoi_sumMem, RFiltration.integralIoi_indic_eq (sumMem_bot_pred_eq N z)]

theorem struct_projLine (c : Struct21 M) (f : ℕ) : Struct27 (c.projLineCoreLib Λ f) where
  fin := Set.Finite.of_finite_image (f := Subtype.val) ((c.fin.image (·.at Λ f)).subset (by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩)) Subtype.val_injective.injOn
  dg a := gen_ne f _ (c.deg a)

def carrierEqAbsNeSupClosed' (Λ : Struct34 K) (M : FinSystem.{0} K) : Sublattice (Pred36 Λ M) where
  carrier := {x | x.fn179 ≠ ∞}
  supClosed' _ hx _ hy := (ne_and_ne2 hx hy).1
  infClosed' _ hx _ hy := (ne_and_ne2 hx hy).2

theorem Struct27.box (h : Struct27 ξ) (h' : Struct27 η) :
    Struct27 (ξ ⊞₂ η) ∧ sum3 N z ξ + sum3 N z η ≤ sum3 N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := RFiltration.integralIoi_add_integralIoi_le_integralIoi_and (sumMemEqEqSubToReal N z) (carrierEqAbsNeSupClosed' Λ M) (sumMem_bot_pred_eq N z)
    (fun _ hx _ hy => sumMem_add_sumMem_le_sumMem_add_sumMem N z hx hy) h.fin h'.fin h.dg h'.dg
  have simple : Struct27 (ξ ⊞₂ η) := ⟨RFiltration.range_step_finite h.fin h'.fin, mem⟩
  exact ⟨simple, by rwa [h.sum_eq_integralIoi_sumMem, h'.sum_eq_integralIoi_sumMem, simple.sum_eq_integralIoi_sumMem]⟩

theorem Struct27.eq54 {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') (h : Struct27 ξ) :
    Struct27 (ξ.eq54 d) ∧ sum3 N z ξ ≤ sum3 N (fun v => d.unit2 (z v)) (ξ.eq54 d) := by
  have simple : Struct27 (ξ.eq54 d) :=
    ⟨RFiltration.range_pushforward_step_finite _ _ _ h.fin, fun a => ne_top_of_le_ne_top (h.dg a) (Pred36.le267 d _)⟩
  refine ⟨simple, ?_⟩
  rw [h.sum_eq_integralIoi_sumMem, simple.sum_eq_integralIoi_sumMem, DefEqEq.eq54, RFiltration.integralIoi_pushforward_eq_integralIoi]
  refine RFiltration.integralIoi_le_integralIoi h.fin (sumMem_bot_pred_eq N z) ?_ ?_ fun a => sumMem_le_sumMem_eq_gt_unit N z d (h.dg a)
  · rw [RFiltration.bot_eq_bot4 _ (Pred36.eq493 d), sumMem_bot_pred_eq]
  · simp only [Pred36.top_pred_eq_top3, sumMem_top_pred_eq, FinSystem.FintypeSubImp.unit2, RFiltration.pushforward_average_eq_average]

theorem continuous_defEq_eq_gt : Continuous fun ξ : DefEqEq Λ M => ∑ v ∈ N, eqEq3 v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (nrm (z v))
    fun ξ η => sub_le_iff_le_add'.1 (eqEq_sub_eqEq_le_nrm_mul_dist ξ η v (z v))).continuous

theorem neDef_and_le_sum {x : ℕ → DefEqEq Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).NeDefDefEq) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ sum3 N z (x n)) :
    ξ.NeDefDefEq ∧ c ≤ sum3 N z ξ := by
  have lim := (((continuous_defEq_eq_gt N z).tendsto ξ).comp hx).sub hc
  have le97 : ∀ n, (x n).integralStepDef.toReal ≤ ∑ v ∈ N, eqEq3 v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have nonneg : ∀ n, 0 ≤ ∑ v ∈ N, eqEq3 v (z v) (x n) - low n := fun n => ENNReal.toReal_nonneg.trans (le97 n)
  have bound : ξ.integralStepDef ≤ ENNReal.ofReal (∑ v ∈ N, eqEq3 v (z v) ξ - c) := by
    rw [← (ENNReal.tendsto_ofReal lim).liminf_eq]
    exact (ξ.integralStep_le_liminf_eq x hx).trans (liminf_le_liminf (.of_forall fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (fin n) (nonneg n)).2 (le97 n)))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound,
    le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' lim nonneg) bound)⟩

def sumMemEqEq (Λ : Struct34 K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : Struct21 M) : ℝ :=
  ∑ v ∈ N, eqEq3 v (z v) (c.projLineCoreLib Λ f) - c.fn179 / Λ.Q f

theorem sumMem_le_sum_projLine (f : ℕ) (c : Struct21 M) : sumMemEqEq Λ N z f c ≤ sum3 N z (c.projLineCoreLib Λ f) :=
  sub_le_sub_left (c.projLine_neDef_and_projLine f).2 _

theorem tendsto_eq_gt_projLine (h : ξ.NeDefDefEq) : ∃ (f : ℕ → ℕ) (c : ℕ → Struct21 M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).projLineCoreLib Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (sum3 N z ξ)) ∧
      ∀ n, low n ≤ sumMemEqEq Λ N z (f n) (c n) := by
  choose f _ c imp2 x3 using fun n : ℕ => ξ.dist_projLine_le_and2 h (Nat.one_div_pos_of_nat (n := n)) 0
  have lim : Tendsto (fun n => (c n).projLineCoreLib Λ (f n)) atTop (𝓝 ξ) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_comm ξ _ ▸ imp2 n) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨f, c, _, lim, ?_, fun n => sub_le_sub_left (x3 n) _⟩
  simpa only [add_zero, Function.comp_apply, sum3] using (((continuous_defEq_eq_gt N z).tendsto ξ).comp lim).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ξ.fn179)

theorem sum_add_sum_le_sum (h : ξ.NeDefDefEq) (h' : η.NeDefDefEq) : NeDefDefEq (ξ ⊞₂ η) ∧ sum3 N z ξ + sum3 N z η ≤ sum3 N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, lim, x2, le⟩ := tendsto_eq_gt_projLine N z h
  obtain ⟨f', c', x3, lim', x4, le'⟩ := tendsto_eq_gt_projLine N z h'
  have box := fun n => (struct_projLine (Λ := Λ) (c n) (f n)).box N z (struct_projLine (c' n) (f' n))
  exact neDef_and_le_sum N z ((continuous_eq_gt_one.tendsto (ξ, η)).comp (lim.prodMk_nhds lim'))
    (fun n => (box n).1.neDef) (x2.add x4) fun n =>
      (add_le_add ((le n).trans (sumMem_le_sum_projLine N z _ _)) ((le' n).trans (sumMem_le_sum_projLine N z _ _))).trans (box n).2

theorem neDef_and_sum_le_sum_eq_gt {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') (h : ξ.NeDefDefEq) :
    (ξ.eq54 d).NeDefDefEq ∧ sum3 N z ξ ≤ sum3 N (fun v => d.unit2 (z v)) (ξ.eq54 d) := by
  obtain ⟨f, c, low, lim, x2, le⟩ := tendsto_eq_gt_projLine N z h
  have eq53 := fun n => (struct_projLine (Λ := Λ) (c n) (f n)).eq54 N z d
  exact neDef_and_le_sum N _ (((RFiltration.lipschitzWith_one_pushforward _ _ _).continuous.tendsto ξ).comp lim)
    (fun n => (eq53 n).1.neDef) x2 fun n => ((le n).trans (sumMem_le_sum_projLine N z _ _)).trans (eq53 n).2

end NSInjInjectiveMem
end ProjLine
end CoreLib
