import Arithmetic.ExplicitBounds.OmegaImpVariable
import Arithmetic.CoreLib.ModP.ToInt
import Arithmetic.CoreLib.NSAbsFinEq.AbsExpLtAbs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq

def FintypeImpComp : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → omegaImpVariable)
  (z : σ → ℝ) (π : ℝ), LocAndISupMapEqEq Z z π → ∀ e : τ ↪ σ, LocAndISupMapEqEq (Z ∘ e) (z ∘ e) π

def FintypeImpDef : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → omegaImpVariable)
  (z : σ → ℝ) (π : ℝ), LocAndISupMapEqEq Z z π → ∀ α, LocAndISup (Z α) (z α) π

def FintypeImpRenamingGroup : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → omegaImpVariable)
  (z : σ → ℝ) (π : ℝ), LocAndISupMapEqEq Z z π → ∀ g : RenamingGroup, LocAndISupMapEqEq (permuteDefUpdateEq g Z) z π

def FintypeImpLoc : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → omegaImpVariable)
  (z : σ → ℝ) (π π' : ℝ), LocAndISupMapEqEq Z z π → (∀ α, Loc (Z' α)) → Pred48 Z Z' π' →
  LocAndISupMapEqEq Z' z (π + π')

def FintypeImpEq : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → omegaImpVariable) (π : ℝ),
  Pred48 Z Z' π → ∀ f : τ → (σ → ℤ) → ℤ,
  Pred48 (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def ImpPrOfEq : Prop := ∀ (X : omegaImpVariable) (x π : ℝ), LocAndISup X x π →
  prOf (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def FintypeImpDefFintypeZEq : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → omegaImpVariable) (π : ℝ),
  Pred48 Z Z' π → Pred48 Z' Z π

def FintypeZ''Imp : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → omegaImpVariable) (π π' : ℝ),
  Pred48 Z Z' π → Pred48 Z' Z'' π' → Pred48 Z Z'' (π + π')

def FintypeDecidableEqNeZero3 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → omegaImpVariable) (E : σ → Omega → ZMod q) (p p' : ℝ), IsUniformEqGt q Z E p → p ≤ p' → IsUniformEqGt q Z E p'

def FintypeImpRenamingGroupLocImp : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → omegaImpVariable) (π : ℝ)
  (g : RenamingGroup), (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → Pred48 Z Z' π →
  Pred48 (permuteDefUpdateEq g Z) (permuteDefUpdateEq g Z') π

def RenamingGroupImpPermuteDef : Prop := ∀ {σ : Type} (g g' : RenamingGroup) (Z : σ → omegaImpVariable),
  permuteDefUpdateEq (g * g') Z = permuteDefUpdateEq g (permuteDefUpdateEq g' Z)

def FintypeImpLe : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → omegaImpVariable) (z : σ → ℝ)
  (π π' : ℝ), LocAndISupMapEqEq Z z π → π ≤ π' → LocAndISupMapEqEq Z z π'

private theorem isProbabilityMeasureMapEqInst {σ : Type} [Finite σ] {Z : σ → omegaImpVariable}
    (l : ∀ α, Loc (Z α)) : IsProbabilityMeasure (mapEqGtDefImp Z) :=
  have := Fintype.ofFinite σ
  (Measure.isProbabilityMeasure_map_iff (measurable_eq_gt2 l).aemeasurable).2 inferInstance

private def toEquivEqOne (g : RenamingGroup) : Omega ≃ᵐ Omega where
  toEquiv := g.1.symm
  measurable_toFun := measurable_one_omega_imp g⁻¹
  measurable_invFun := measurable_one_omega_imp g

theorem fintypeImp25 : FintypeImpComp := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have := isProbabilityMeasureMapEqInst h.1
  have h1 : mapEqGtDefImp (Z ∘ e) = (mapEqGtDefImp Z).map fun x b => x (e b) := by
    rw [mapEqGtDefImp, mapEqGtDefImp, Measure.map_map Measurable.of_discrete (measurable_eq_gt2 h.1)]
    rfl
  rw [h1, show (Measure.pi fun b => fn34 ((z ∘ e) b)) = _ from
    (map_eq_gt_eq_gt (fun α => fn34 (z α)) e).symm]
  exact (iSup_map_le_iSup _ _ _).trans h.2

theorem fintypeImp26 : FintypeImpDef := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have := isProbabilityMeasureMapEqInst h.1
  have h1 : eqGt12.map (Z α) = (mapEqGtDefImp Z).map fun x => x α := by
    rw [mapEqGtDefImp, Measure.map_map Measurable.of_discrete (measurable_eq_gt2 h.1)]
    rfl
  rw [h1, ← (measurePreserving_eval (fun α => fn34 (z α)) α).map_eq]
  exact (iSup_map_le_iSup _ _ _).trans h.2

theorem fintypeImp32 : FintypeImpRenamingGroup := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).permute g, ?_⟩
  have e : mapEqGtDefImp (permuteDefUpdateEq g Z) = mapEqGtDefImp Z := by
    have h' := Measure.map_map (μ := eqGt12) (measurable_eq_gt2 h.1) (measurable_one_omega_imp g⁻¹)
    rw [map_one_eq_eqGt] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem fintypeImp36 : FintypeImpLoc := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := isProbabilityMeasureMapEqInst h.1
  have := isProbabilityMeasureMapEqInst l'
  have h1 : iSupSetAbs (mapEqGtDefImp Z') (mapEqGtDefImp Z) ≤ π' := by
    refine (iSup_map_le_real (ModP.Loc.piProd l') (ModP.Loc.piProd h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  linarith [h.2, iSup_le_iSup_add (mapEqGtDefImp Z') (mapEqGtDefImp Z) (Measure.pi fun α => fn34 (z α))]

theorem fintypeImp11 : FintypeImpEq := by
  intro σ τ _ Z Z' π h f
  refine le_trans (measureReal_mono fun ω ⟨β, hβ⟩ => ?_) h
  by_contra hc
  exact hβ (congrArg (f β) (funext fun α => not_not.1 fun hα => hc ⟨α, hα⟩))

theorem impPr : ImpPrOfEq := by
  intro X x π ⟨hl, ht⟩
  have key := abs_real_sub_real (eqGt12.map X) (fn34 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (measurable2 hl) MeasurableSet.of_discrete,
    measureReal_def (fn34 _), NSAbsExpLt.abs_exp_lt_abs, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem fintypeImp15 : FintypeImpDefFintypeZEq := by
  intro σ _ Z Z' π h
  refine le_trans (measureReal_mono fun ω ⟨α, hα⟩ => ?_) h
  exact ⟨α, Ne.symm hα⟩

theorem fintypeZ : FintypeZ''Imp := by
  intro σ _ Z Z' Z'' π π' h h'
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (measureReal_mono fun ω (hω : ∃ α, Z α ω ≠ Z'' α ω) => ?_)
    (measureReal_union_le (μ := eqGt12) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω})
  obtain ⟨α, hα⟩ := hω
  by_cases h1 : Z α ω = Z' α ω
  · exact Or.inr ⟨α, h1 ▸ hα⟩
  · exact Or.inl ⟨α, h1⟩

theorem fintypeDecidable37 : FintypeDecidableEqNeZero3 := fun _ _ _ _ _ _ h hp => ⟨h.1, h.2.trans hp⟩

theorem fintypeImp27 : FintypeImpRenamingGroupLocImp := by
  intro σ _ Z Z' π g _ _ h
  have hP : eqGt12.map (toEquivEqOne g) = eqGt12 := map_one_eq_eqGt g⁻¹
  refine le_of_eq_of_le ?_ h
  change eqGt12.real (toEquivEqOne g ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) = _
  rw [measureReal_def, ← (toEquivEqOne g).map_apply, hP]
  rfl

theorem renamingGroup : RenamingGroupImpPermuteDef := fun _ _ _ => rfl

theorem fintypeImp9 : FintypeImpLe :=
  fun _ _ _ _ h le => ⟨h.1, h.2.trans le⟩

end ExplicitBounds2
