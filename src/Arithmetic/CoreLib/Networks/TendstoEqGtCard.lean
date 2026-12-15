module

public import Arithmetic.CoreLib.Networks.TameAnd
import Arithmetic.CoreLib.Networks.NonemptyZeroImp3
import Arithmetic.CoreLib.Networks.DimOfISupEqGtStepSubEq
import Arithmetic.CoreLib.Networks.TendstoEqGtMulLogOneDiv

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks
open MeasureTheory
variable {r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem integrableOn_eq_gt_exp (h : MoveFintypeImp r) {ρ : ZeroImpSubUnitImp r} (m : ZeroTrivObjZero ρ) {I : Finset BitIdx} (A : VarPathBitIdxImp r I)
    (s : ImpImp4 BitIdx σ κ) (hs : s.AndAnd (field45 I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun β => Real.exp (a * β) * FinSystem.dimOf (iSupAlongEq s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    eqGtTrivObj r s a = ∫ β, a * Real.exp (a * β) * FinSystem.dimOf (iSupAlongEq s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := A.r.nonempty_zeroImp5
  obtain ⟨hi, e⟩ := NSBotLeLe.eq350 ρ' (s.v.map (↑)) s.β h hs.1 ha
  simp only [NSBotLeLe.dimOf_iSup_eq_gt_step_sub_eq m ρ' s.v hs.1]
  refine ⟨integrableOn_univ.2 ((hi.const_mul a⁻¹).congr (.of_forall fun β => ?_)), Eq.trans ?_ e⟩
  · simp only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · exact congrArg NNReal.toReal (A.agree _ (fun i => ⟨aux48 (s.x i) a, a * s.β i⟩) _ (fun _ => field_trivObj2 I)
      fun i => (hs.1 i).aux48 a).symm

theorem tendsto_eq_gt_card (h : MoveFintypeImp r) {ρ : ZeroImpSubUnitImp r} (m : ZeroTrivObjZero ρ) {I : Finset BitIdx} (A : VarPathBitIdxImp r I)
    (s : ImpImp4 BitIdx σ κ) (hs : s.AndAnd (field45 I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) * (L * (Real.log (eqGtTrivObj r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (finiteEqOfFinite m.F s)) := by
  set f := fun β => FinSystem.dimOf (iSupAlongEq s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have deg : finiteEqOfFinite m.F s = ∫ β, (f β - if β < 0 then (Fintype.card σ : ℝ) else 0) := by
    rw [finiteEqOfFinite, dite_eq_left (Finite.of_fintype σ), Subsingleton.elim (Fintype.ofFinite σ) ‹_›]
  have top : FinSystem.dimOf (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [FinSystem.dimOf_top_sub_eq, h.totalOf m, mul_one]
  have anti : Antitone f := fun β β' hβ =>
    FinSystem.dimOf_le_dimOf2 (iSup_mono fun i => NSBotLeLe.along_along _ ((m.F (s.x i)).anti (sub_le_sub_right hβ _)))
  have le : ∀ β, f β ≤ Fintype.card σ := fun β => top ▸ FinSystem.dimOf_le_dimOf2 le_top
  choose e he using hs.2
  rw [deg]
  refine NSBotLeLe.tendsto_eq_gt_mul_log_one_div anti.measurable (fun _ => FinSystem.zero_le_dimOf _) le
    (fun a ha => (integrableOn_eq_gt_exp h m A s hs ha).imp_left integrableOn_univ.1) ?_
  have tail : ∀ j, IntegrableOn (fun β => m.W.N.totalOf - FinSystem.dimOf ((m.F (s.x (e j))).step (β - s.β (e j))))
      (Set.Iio 0) := fun j => by
    have := (NSBotLeLe.integrableOn_eq_gt_totalOf (m.F (s.x (e j))) (-s.β (e j))).integrable_indicator measurableSet_Iio
    refine (integrable_indicator_iff measurableSet_Iio).1 ((this.comp_sub_right (s.β (e j))).congr
      (.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    rfl
  refine (integrable_finsetSum univ fun j _ => tail j).mono' (measurable_const.sub anti.measurable).aestronglyMeasurable
    (.of_forall fun β => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.2 (le β)), ← top]
  exact NSBotLeLe.dimOf_top_sub_dimOf s.v _ e he

end CoreLib.Networks
