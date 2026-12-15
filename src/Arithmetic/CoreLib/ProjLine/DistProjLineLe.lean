module

public import Arithmetic.CoreLib.ProjLine.SatIsMonotoneOnAndMemOfAtTopExists

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity ModularVal
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace NSAnd6

omit [Infinite K] in
theorem integrable_eq_gt_step4 (c : Struct21 M) (χ : SatIsSaturatedNamespace M → ℝ) (h₀ : χ (SatIsSaturatedNamespace.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SatIsSaturatedNamespace.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_eq_gt_sub c.anti c.fin (fun a ha => (le_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha).antisymm (const_bot_le _)) χ h₀

omit [Infinite K] in
theorem integrable_eq_gt_step5 (c : Struct21 M) : Integrable fun a => (c.step a).fn179 := by
  simpa [(SatIsSaturatedNamespace.const_bddAbove_and_const _).2] using integrable_eq_gt_step4 c SatIsSaturatedNamespace.fn179 (SatIsSaturatedNamespace.const_bddAbove_and_const _).2

def stepEqStepEqRange_comp (y : DefEqEq Λ M) (fin : (range y.step).Finite) (F : Pred36 Λ M → SatIsSaturatedNamespace M) (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).BddAboveRangeEq) (top : F ⊤ = SatIsSaturatedNamespace.const ⊤) (bot : F ⊥ = SatIsSaturatedNamespace.const ⊥) : Struct21 M where
  step a := F (y.step a)
  fin := range_comp F y.step ▸ fin.image F
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := RFiltration.step_eq_step fin a
    refine ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F (le_antisymm (e ▸ y.anti ?_) (y.anti hs.2))⟩
    simpa using hs.1.le
  low := by
    obtain ⟨R, hR⟩ := RFiltration.aux152 fin
    exact ⟨-R, by rw [hR.low _ le_rfl, top]⟩
  high := by
    obtain ⟨R, hR⟩ := RFiltration.aux152 fin
    exact ⟨R + 1, by rw [hR.high _ (lt_add_one _), bot]⟩

theorem gen_eq2 {f : ℕ} {𝔟 : SatIsSaturatedNamespace M} {S : M.Sub Unit} (e : 𝔟 = SatIsSaturatedNamespace.const S) (h : 𝔟.BddAboveRangeEq) :
    Pred36.gen Λ f 𝔟 h = Pred36.fn274 Λ S := by
  subst e; exact Subtype.ext (gen_const_one_eq f S h)

theorem dist_projLine_le_and {y : DefEqEq Λ M} (fin : (range y.step).Finite) (hy : ∀ a, (y.step a).fn179 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : Struct21 M, dist y (c.projLineCoreLib Λ f) ≤ ε ∧ c.fn179 / Λ.Q f ≤ y.fn179 + ε := by
  obtain ⟨R, hR⟩ := RFiltration.aux152 fin
  obtain ⟨δ, hδ, δ₁, δ₂⟩ : ∃ δ > 0, 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 ∧ 2 * R * δ ≤ ε := by
    have small : ∀ (C : ℝ) {e : ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ ≤ e := fun C e he =>
      nhdsWithin_le_nhds ((continuous_const_mul C).continuousAt.eventually_le_const (by simpa using he))
    exact (eventually_mem_nhdsWithin.and ((small _ (sq_pos_of_pos hε)).and (small _ hε))).exists
  have mem : ∀ a, y.step a ∈ fin.toFinset := fun a => fin.mem_toFinset.2 (mem_range_self a)
  filter_upwards [satIs_monotoneOn_and_mem_of_atTop_exists fin.toFinset (by rw [fin.coe_toFinset]; exact y.anti.isChain_range)
    (fun x hx => by obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx; exact hy a) hδ] with f ⟨F, mono, good, top, bot⟩
  let c := stepEqStepEqRange_comp y fin F (fin.coe_toFinset ▸ mono) (fun a => (good _ (mem a)).fin) top bot
  have hc : RFiltration.Eq5 (c.projLineCoreLib Λ f) R :=
    ⟨fun a ha => (gen_eq2 ((congrArg F (hR.low a ha)).trans top) (c.deg a)).trans Pred36.top_sub_unit_eq,
      fun a ha => (gen_eq2 ((congrArg F (hR.high a ha)).trans bot) (c.deg a)).trans Pred36.bot_sub_unit_eq⟩
  have imp2 : ∀ a, spread (y.step a) ((c.projLineCoreLib Λ f).step a) ≤ δ := fun a => (good _ (mem a)).imp2
  refine ⟨c, (RFiltration.dist_le_mul_mul R.coe_nonneg hR hc (fun a => (rel_le_spread _ _).trans (imp2 a))
    fun a => (rel_le_spread _ _).trans ((spread_eq_spread2 _ _).trans_le (imp2 a))).trans (Real.sqrt_le_iff.2 ⟨hε.le, δ₁⟩), ?_⟩
  have subSub : ∫ a, ((c.step a).fn179 / Λ.Q f - (y.step a).fn179.toReal) ≤ 2 * R * δ :=
    hR.integral_le R.coe_nonneg fin (fun x => (F x).fn179 / Λ.Q f - x.fn179.toReal)
      (by simp [bot, (SatIsSaturatedNamespace.const_bddAbove_and_const _).2, bot_pred_eq_zero]) (by simp [top, (SatIsSaturatedNamespace.const_bddAbove_and_const _).2, top_pred_eq_zero])
      fun a => sub_le_iff_le_add'.2 (good _ (mem a)).dg
  rw [integral_sub ((integrable_eq_gt_step5 c).div_const _)
    (RFiltration.integrable_eq_gt_step fin (fun S => S.fn179.toReal) (by simp [bot_pred_eq_zero]) (by simp [top_pred_eq_zero])), integral_div] at subSub
  rw [DefEqEq.fn179, integralStep_eq_ofReal_integral_step_toReal fin hy, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  exact (sub_le_iff_le_add'.1 subSub).trans (add_le_add_right δ₂ _)

theorem dist_projLine_le (ξ : DefEqEq Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : Struct21 M, dist ξ (c.projLineCoreLib Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, imp2⟩ := range_step_finite_and_step ξ (half_pos hε)
  filter_upwards [dist_projLine_le_and fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.projLineCoreLib Λ f)]⟩

theorem dist_projLine_le_and_div_le_add {ξ : DefEqEq Λ M} (h : ξ.NeDefDefEq) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : Struct21 M, dist ξ (c.projLineCoreLib Λ f) ≤ ε ∧ c.fn179 / Λ.Q f ≤ ξ.fn179 + ε := by
  obtain ⟨y, fin, hy, imp2, le⟩ := range_step_finite_and_step_ne_and h (half_pos hε)
  filter_upwards [dist_projLine_le_and fin hy (half_pos hε)] with f ⟨c, hc, dg⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.projLineCoreLib Λ f)], by linarith⟩

end NSAnd6
end ProjLine
end CoreLib
