module

public import Arithmetic.CoreLib.Place.OfDistLe
import Arithmetic.CoreLib.Closed.LimUnderInclOfStep
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace CoreLib.Place2.NSInclOfLe
open Closed2 Closed2.TotalOfEqOne
variable {𝔏 : Type} [ValLattice 𝔏] (v : Place2 𝔏) {z z' : RFiltration 𝔏}

theorem inclOf_mem_unit (S : 𝔏) : v.inclOf S ∈ v.T.C Unit := (v.pure S).1

theorem inclOf_le2 (S : 𝔏) : v.inclOf S ≤ v.T.o := pow_unit_eq2 v.T.o ▸ (v.pure S).2.1

theorem mem5 (z : RFiltration 𝔏) : (v.rFiltrationImp z).pt.1 ∈ v.T.C Unit := v.T.fintypeLe _ (v.rFiltrationImp z).pt.2

theorem inclOf_step_le_powerOf (hz : (range z.step).Finite) (c : ℝ) : v.inclOf (z.step c) ≤ v.T.powerOf c (v.rFiltrationImp z).pt.1 := by
  have le := (powerOf_le_powerOf_iff c (v.T.fintypeMemPowerOf _ _ (inclOf_mem_unit v _)) (mem5 v z)).2 ((v.rFiltrationRangeStep z hz).1 (mem_range_self c))
  rwa [← powerOf_add_powerOf _ _ (inclOf_mem_unit v _), add_neg_cancel, powerOf_zero_eq2 (inclOf_mem_unit v _)] at le

theorem rFiltration_one_le (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.rFiltrationImp z).pt.1 ≤ v.T.powerOf (-M) (v.inclOf (z.step c)) ⊔ v.T.powerOf (-c) v.T.o := by
  have hs := RFiltration.struct_step hz
  obtain ⟨R, -, -, top⟩ := hs.and2
  refine ⟨max M₀ R, le_max_left _ _, (v.rFiltrationRangeStep z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((powerOf_le_powerOf_iff _ (inclOf_mem_unit v _) mem_unit4).2 (inclOf_le2 v _)).trans
      (powerOf_le_powerOf2 (neg_le_neg h₁) mem_unit4)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((powerOf_le_powerOf_iff _ (inclOf_mem_unit v _) (inclOf_mem_unit v _)).2 (v.inclOf.monotone (hs.anti h₁))).trans
      (powerOf_le_powerOf2 (neg_le_neg (h₂.trans (le_max_right _ _))) (inclOf_mem_unit v _))).trans le_sup_left
  · rw [top β h₂, v.inclOf_bot_eq_bot, powerOf_bot_sub_eq_bot]
    exact bot_le

theorem powerOf_rFiltration_one_le (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.powerOf c (v.rFiltrationImp z).pt.1 ≤ v.T.window φ (v.inclOf (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := rFiltration_one_le v hz (c - φ) c
  set S := v.inclOf (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := inclOf_mem_unit v _
  have ho : v.T.o ∈ v.T.C Unit := mem_unit4
  have one3 := (powerOf_le_powerOf_iff c (mem5 v z) ((v.T.C Unit).sup_mem (v.T.fintypeMemPowerOf _ _ hS) (v.T.fintypeMemPowerOf _ _ ho))).2 le
  rw [powerOf_eq_powerOf _ (v.T.fintypeMemPowerOf _ _ hS) (v.T.fintypeMemPowerOf _ _ ho), ← powerOf_add_powerOf _ _ hS, ← powerOf_add_powerOf _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at one3
  have pure := powerOf_powerOf_eq_powerOf (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, powerOf_zero_eq2 ho, powerOf_zero_eq2 hS] at pure
  refine (inf_le_inf_left _ one3).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.zeroLeImpFintypeMem φ hφ _ ho), inf_comm, pure, window, pow_unit_eq2]

theorem rel_inclOf_step_window_inclOf_step (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.inclOf (z.step c)) (v.T.window φ (v.inclOf (z'.step (c - φ))))).toReal ≤ dist (v.rFiltrationImp z) (v.rFiltrationImp z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.toSubUnitFintype.rel_ne6 (v.rFiltrationImp z).pt (v.rFiltrationImp z').pt) ?_) (rel_one_toReal_le_dist _ _)
  calc v.T.rel (v.inclOf (z.step c)) (v.T.window φ (v.inclOf (z'.step (c - φ))))
      ≤ v.T.rel (v.inclOf (z.step c)) (v.inclOf (z.step c) ⊓ v.T.powerOf c (v.rFiltrationImp z').pt.1) :=
        v.T.rel_le_rel3 _ ((inf_le_inf_right _ (inclOf_le2 v _)).trans (powerOf_rFiltration_one_le v hz' c hφ))
    _ = v.T.rel (v.inclOf (z.step c)) (v.T.powerOf c (v.rFiltrationImp z').pt.1) := v.T.fintypeSubRelEqRel _ _
    _ ≤ v.T.rel (v.T.powerOf c (v.rFiltrationImp z).pt.1) (v.T.powerOf c (v.rFiltrationImp z').pt.1) := v.T.rel_le_rel7 (inclOf_step_le_powerOf v hz c) _
    _ = v.T.rel (v.rFiltrationImp z).pt.1 (v.rFiltrationImp z').pt.1 := rel_powerOf_eq c (mem5 v z) (mem5 v z')

end CoreLib.Place2.NSInclOfLe
