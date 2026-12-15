module

public import Arithmetic.CoreLib.ProjLine.ProjLineCoreLib
public import Arithmetic.CoreLib.RFiltration.IntegrableEqGtSub

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity ModularVal
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace NSAnd6

def subERealTheorem (x : Pred36 Λ M) : EReal := -(x.fn179 : EReal)

theorem top_pred_eq_zero : Pred36.fn179 (⊤ : Pred36 Λ M) = 0 := Pred36.top_sub_unit_eq (Λ := Λ) (M := M) ▸ Pred36.eqZero2 ⊤
theorem bot_pred_eq_zero : Pred36.fn179 (⊥ : Pred36 Λ M) = 0 := Pred36.bot_sub_unit_eq (Λ := Λ) (M := M) ▸ Pred36.eqZero2 ⊥

omit [Infinite K] in
private theorem le_subE_iff_le {x : Pred36 Λ M} {c : EReal} : c ≤ subERealTheorem x ↔ c ≤ 0 ∧ x.fn179 ≤ (-c).toENNReal := by
  rw [subERealTheorem, EReal.le_neg]
  refine ⟨fun h => ⟨EReal.neg_le_neg_iff.1 ?_, ?_⟩, fun h => ?_⟩
  · simpa using (EReal.coe_ennreal_nonneg _).trans h
  · simpa using EReal.toENNReal_le_toENNReal h
  · rw [← EReal.coe_toENNReal (x := -c) (by simpa using EReal.neg_le_neg_iff.2 h.1)]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h.2

theorem botDeg_subE_pred_imp : RFiltration.BotDegBot (subERealTheorem : Pred36 Λ M → EReal) where
  bot := by simp [subERealTheorem, bot_pred_eq_zero]
  top := by simp [subERealTheorem, top_pred_eq_zero]
  ne_top x := by simp [subERealTheorem]
  sup x y := by
    have neg : ∀ a b : ℝ≥0∞, -(a : EReal) + -(b : EReal) = -((a + b : ℝ≥0∞) : EReal) := fun a b => by
      rw [EReal.coe_ennreal_add, EReal.neg_add (by simp) (by simp), sub_eq_add_neg]
    rw [subERealTheorem, subERealTheorem, subERealTheorem, subERealTheorem, neg, neg, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact Pred36.add_le_add12 x y
  field152 := by
    let := ModularVal.distEqSpread (L := Pred36 Λ M)
    refine upperSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
    exact le_subE_iff_le.2 ⟨(le_subE_iff_le.1 (hx 0)).1, Pred36.aux66 x y _ (tendsto_iff_dist_tendsto_zero.1 lim)
      fun i => (le_subE_iff_le.1 (hx i)).2⟩

theorem leInner_zero : RFiltration.LeInner_ (subERealTheorem : Pred36 Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [subERealTheorem, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [RFiltration.zero_rFiltration_step_zero]
  split_ifs <;> simp [subERealTheorem, top_pred_eq_zero, bot_pred_eq_zero]

theorem eq_sub2 (ξ : DefEqEq Λ M) : RFiltration.sub5 subERealTheorem 0 ξ = ξ.integralStepDef := by
  simp [RFiltration.sub5, DefEqEq.integralStepDef, subERealTheorem, sub_eq_add_neg]

theorem lowerSemicontinuous_integralStep_defEq_imp : LowerSemicontinuous (DefEqEq.integralStepDef : DefEqEq Λ M → ℝ≥0∞) :=
  funext (eq_sub2 (Λ := Λ) (M := M)) ▸ leInner_zero.lowerSemicontinuous_sub_deg botDeg_subE_pred_imp

theorem step_ne {ξ : DefEqEq Λ M} (fin : (range ξ.step).Finite) (h : ξ.NeDefDefEq) (a : ℝ) : (ξ.step a).fn179 ≠ ∞ := by
  obtain ⟨b, hb, e⟩ := RFiltration.step_eq_step fin a
  refine fun top => h (top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [← top, le_antisymm (ξ.anti hc.1 |>.trans e.le) (ξ.anti hc.2)]]
  simp [hb]

theorem integralStep_eq_ofReal_integral_step_toReal {ξ : DefEqEq Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).fn179 ≠ ∞) :
    ξ.integralStepDef = ENNReal.ofReal (∫ a, (ξ.step a).fn179.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (RFiltration.integrable_eq_gt_step fin (fun S => S.fn179.toReal) (by simp [bot_pred_eq_zero]) (by simp [top_pred_eq_zero]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h _), DefEqEq.integralStepDef]

theorem range_step_finite_and_step_ne_and {ξ : DefEqEq Λ M} (h : ξ.NeDefDefEq) {ε : ℝ} (hε : 0 < ε) : ∃ y : DefEqEq Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).fn179 ≠ ∞) ∧ dist ξ y < ε ∧ y.fn179 ≤ ξ.fn179 := by
  obtain ⟨y, fin, -, imp2, le⟩ := leInner_zero.range_step_finite_and2 botDeg_subE_pred_imp ξ hε
  rw [eq_sub2, eq_sub2] at le
  exact ⟨y, fin, step_ne fin (ne_top_of_le_ne_top h le), imp2, ENNReal.toReal_mono h le⟩

theorem range_step_finite_and_step (ξ : DefEqEq Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : DefEqEq Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).fn179 ≠ ∞) ∧ dist ξ y < ε := by
  have dense := RFiltration.dense_rFiltration_abs_range (𝒟 := {x : Pred36 Λ M | x.fn179 ≠ ∞}) (by simp [top_pred_eq_zero]) (by simp [bot_pred_eq_zero])
    (fun x hx y hy => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (le_self_add.trans (Pred36.add_le_add12 x y)))
    fun x δ hδ => by
      obtain ⟨f, 𝔟, h, imp2⟩ := x.2 _ (half_pos hδ)
      exact ⟨Pred36.gen Λ f 𝔟 h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Pred36.gen_le_ofReal_div f 𝔟 h),
        ((Pred36.spread_le_iff_spread x (Pred36.gen Λ f 𝔟 h) _).2 imp2).trans_lt (half_lt_self hδ)⟩
  obtain ⟨y, hy, imp2⟩ := Metric.mem_closure_iff.1 (dense ξ) ε hε
  exact ⟨y, hy.1, hy.2, imp2⟩

end NSAnd6
end ProjLine
end CoreLib
