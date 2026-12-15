module

public import Arithmetic.CoreLib.NSAux.DimOfEqMapEndEq
public import Arithmetic.CoreLib.FinSystem.Isometry
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace CoreLib.NSAux9
universe u
open LatticeSystem LatticeSystem.Sub FinSystem MetricCone

variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem joint_eq_card_ge (x y : M.F) : RFiltration.joint (eq61 ι x) (eq61 ι y) = (Fintype.card ι : ℝ≥0) • RFiltration.joint x y :=
  RFiltration.joint_eq _ _ fun a b => by
    rw [measureReal_nnreal_smul_apply, RFiltration.joint_real_ici_eq_step, step_eq_step_pow, step_eq_step_pow, ← pow_eq_pow3, eq_dimOf, eq_dimOf, dimOf_eq_pow_eq_card_mul_dimOf,
      NNReal.coe_natCast]

theorem lawOn_eq_card_ge (x : M.F) : (eq61 ι x).lawOn = (Fintype.card ι : ℝ≥0) • x.lawOn := by
  rw [RFiltration.lawOn, joint_eq_card_ge, Measure.map_smul _ (by fun_prop), RFiltration.lawOn]

theorem eq547 (x y : M.F) : eq61 ι (x ⊞₂ y) = eq61 ι x ⊞₂ eq61 ι y := by
  have law : (eq61 ι (x ⊞₂ y)).lawOn = (eq61 ι x ⊞₂ eq61 ι y).lawOn := by
    rw [lawOn_eq_card_ge, RFiltration.lawOn_eq_joint_map, RFiltration.lawOn_eq_joint_map, joint_eq_card_ge, Measure.map_smul _ (by fun_prop)]
  ext1
  funext c
  refine (ModularVal.eq179 ?_ (by rw [← RFiltration.real_ici_eq_step, ← RFiltration.real_ici_eq_step, law])).symm
  refine RFiltration.step_le_step3 (fun a b => ?_) c
  rw [step_eq_step_pow, step_eq_step_pow, step_eq_step_pow, ← pow_eq_pow3]
  exact pow_le_pow6 (RFiltration.step_le_step_add x y a b)

theorem zero_eq_zero27 : eq61 ι (0 : M.F) = 0 := by
  ext1
  funext a
  rw [step_eq_step_pow, RFiltration.zero_rFiltration_step_zero, RFiltration.zero_rFiltration_step_zero]
  split_ifs
  exacts [pow_top_sub_unit_eq_top, bot_sub_unit_pow]

theorem opposite15 {x x' : M.F} (h : RFiltration.Opposite x x') : RFiltration.Opposite (eq61 ι x) (eq61 ι x') := by
  rw [RFiltration.Opposite, ← eq547, h, zero_eq_zero27]

theorem unit_eq4 (x : M.F) : eq61 Unit x = x := RFiltration.ext (funext fun a => pow_unit_eq2 (x.step a))

theorem pred_mem {x x' : M.F} (h : RFiltration.Opposite x x') : ∃ E : Set M.toLatticeSystem.carrierEqAbsExistsMemMul_mem',
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), RFiltration.Pred37 (eq61 ι x) (eq61 ι x') S ↔ ∀ e ∈ E, S.mapEnd e ≤ S := by
  choose e he h₁ h₂ using fun a (ha : x.lawOn {a} = 0) => mul_eq_and_mapEnd (h.isCompl5 ha)
  have cut : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι) a ha,
      S.mapEnd (e a ha) ≤ S ↔ S = S ⊓ (eq61 ι x).step a ⊔ S ⊓ (eq61 ι x').step (-a) := fun ι _ S a ha => by
    rw [mapEnd_le_iff_eq (he a ha), top_sub_mapEnd_eq, top_sub_mapEnd_eq (1 - e a ha), h₁, h₂, step_eq_step_pow, step_eq_step_pow]
  refine ⟨{f | ∃ a ha, e a ha = f}, fun ι _ S => ((opposite15 h).pred_iff2 S).trans ⟨?_, fun hS a ha => ?_⟩⟩
  · rintro hS _ ⟨a, ha, rfl⟩
    exact (cut ι S a ha).2 (hS a (by rw [lawOn_eq_card_ge, Measure.smul_apply, ha, _root_.smul_zero]))
  · obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subtype.ext (Subsingleton.elim _ _)
    · rw [lawOn_eq_card_ge, Measure.smul_apply, smul_eq_zero] at ha
      have atom := ha.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      exact (cut ι S a atom).1 (hS _ ⟨a, atom, rfl⟩)

theorem pred_map {x x' : M.F} (h : RFiltration.Opposite x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : RFiltration.Pred37 (eq61 ι x) (eq61 ι x') S) : RFiltration.Pred37 (eq61 κ x) (eq61 κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := pred_mem h
  refine (hE κ _).2 fun e he => ?_
  rw [map_mapEnd_eq_mapEnd]
  exact Sub.map_le_map2 t ((hE ι S).1 hS e he)

theorem pred_pullback {x x' : M.F} (h : RFiltration.Opposite x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : RFiltration.Pred37 (eq61 κ x) (eq61 κ x') S) : RFiltration.Pred37 (eq61 ι x) (eq61 ι x') (S.pullback t) := by
  obtain ⟨E, hE⟩ := pred_mem h
  refine (hE ι _).2 fun e he => ?_
  rw [← map_le_iff_le_pullback, ← map_mapEnd_eq_mapEnd]
  exact (mapEnd_le_mapEnd e (pullback_map_le t S)).trans ((hE κ S).1 hS e he)

theorem pred69 {x x' : M.F} (h : RFiltration.Opposite x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, RFiltration.Pred37 x x' U)
    {S : M.Sub ι} (hS : Struct70 𝒰 ι S) : RFiltration.Pred37 (eq61 ι x) (eq61 ι x') S := by
  induction hS with
  | gen hU => rw [unit_eq4, unit_eq4]; exact h𝒰 _ hU
  | bot => exact (opposite15 h).pred_bot_and_pred_top_and_supClosed.1
  | inf _ _ a b => exact (opposite15 h).pred_bot_and_pred_top_and_supClosed.2.2.2.1 a b
  | sup _ _ a b => exact (opposite15 h).pred_bot_and_pred_top_and_supClosed.2.2.1 a b
  | map t _ a => exact pred_map h t a
  | comap t _ a => exact pred_pullback h t a

end CoreLib.NSAux9
