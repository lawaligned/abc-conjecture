module

public import Arithmetic.CoreLib.TopMemBot.PowMulRelStep
public import Arithmetic.CoreLib.MeasureFinIsFiniteMeasure.MeasureFinIsFiniteMeasure

@[expose] public section

open MeasureTheory
noncomputable section
namespace CoreLib
variable {L : Type*} [ValLattice L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem RFiltration.Opposite.topMem_abs_pred {x x' : RFiltration L} (h : RFiltration.Opposite x x') : TopMemBot {S | RFiltration.Pred37 x x' S} :=
  let ⟨bot, top, sup, inf, lim⟩ := h.pred_bot_and_pred_top_and_supClosed
  ⟨top, bot, fun _ ha _ hb => sup ha hb, fun _ ha _ hb => inf ha hb, fun _ ha => lim ha⟩

namespace TopMemBot
variable (h : TopMemBot 𝒟) (C : MeasureFinIsFiniteMeasure Ω L)

@[reducible] def measurableSet'EqMeasurableSet : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨.empty, C.cell_empty_eq_bot ▸ h.bot, by rw [Set.compl_empty, C.cellUnivEq]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := by
    refine ⟨.iUnion fun i => (hE i).1, ?_, ?_⟩
    · rw [C.cell_eq_iSup_cell2 fun i => (hE i).1]
      exact h.iSup_mem fun i => (hE i).2.1
    · rw [Set.compl_iUnion, C.cell_eq_iInf_cell fun i => (hE i).1.compl]
      exact h.iInf_mem fun i => (hE i).2.2

theorem measurable_measurableSet {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (field98 : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.measurableSet'EqMeasurableSet C] g := by
  refine @measurable_of_Ici _ _ _ _ _ (h.measurableSet'EqMeasurableSet C) _ _ _ g fun a => ⟨hg measurableSet_Ici, up a, ?_⟩
  have below : (g ⁻¹' Set.Ici a)ᶜ = ⋃ n : ℕ, {ω | -a + 1 / (n + 1) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun lt => ?_, fun ⟨n, le⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
      exact ⟨n, by linarith⟩
    · linarith [(Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / (n + 1))]
  rw [below, C.cell_eq_iSup_cell2 fun n => measurableSet_le measurable_const hg.fun_neg]
  exact h.iSup_mem fun n => field98 _

include h in
theorem cell_inv_mem {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (field98 : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟) {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have field91 : Measurable[h.measurableSet'EqMeasurableSet C] g := @Measurable.of_eval _ _ _ (h.measurableSet'EqMeasurableSet C) _ g fun i =>
    h.measurable_measurableSet C ((measurable_pi_apply i).comp hg) (up i) (field98 i)
  exact (field91 hF).2.1
end TopMemBot

end CoreLib
