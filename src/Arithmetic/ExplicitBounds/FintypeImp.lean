import Arithmetic.ExplicitBounds.OmegaImpVariable
import Arithmetic.CoreLib.ModP.ToInt
import Arithmetic.CoreLib.NSAbsFinEq.ZModIsUniformEqGtOfExistsUnit

open MeasureTheory
noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq

def FintypeImpFinsetCoordIdxDependsOn : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → omegaImpVariable) (I : Finset CoordIdx)
  (π : ℝ), (∀ α, DependsOn (Z α) (I : Set CoordIdx)) → (∀ α, DependsOn (Z' α) (I : Set CoordIdx)) →
  iSupSetAbs (mapEqGtDefImp Z) (mapEqGtDefImp Z') ≤ π →
  ∃ g : RenamingGroup, Renaming g.1 I ∧ Pred48 (permuteDefUpdateEq g Z) Z' π

def FintypeImpLocImpLoc : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → omegaImpVariable) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → iSupSetAbs (mapEqGtDefImp Z) (mapEqGtDefImp Z') ≤ π →
  ∃ g : RenamingGroup, Pred48 (permuteDefUpdateEq g Z) Z' π

def LocAndImpZero : Prop := ∀ (X : omegaImpVariable) (x π : ℝ), LocAndISup X x π → 0 ≤ x →
  ∃ g : RenamingGroup, prOf (fun ω => permute g (ModP.toIntCoordOfMul x 0) ω ≠ X ω) ≤ π

def FintypeImpExists : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → omegaImpVariable)
  (z : σ → ℝ) (π π' : ℝ), LocAndISupMapEqEq Z z π → LocAndISupMapEqEq Z' z π' →
  ∃ g : RenamingGroup, Pred48 (permuteDefUpdateEq g Z) Z' (π + π')

private theorem pred_permuteDef {σ : Type} (g : RenamingGroup) (Z Z' : σ → omegaImpVariable) (π : ℝ)
    (h : eqGt12.real {ω | permute g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) :
    Pred48 (permuteDefUpdateEq g Z) Z' π := by
  unfold Pred48 prOf
  refine le_of_eq_of_le (congrArg eqGt12.real (Set.ext fun ω => ?_)) h
  simp only [Set.mem_ofPred_eq, Ne, funext_iff, not_forall]
  rfl

private instance isProbabilityMeasureMapEqInst {σ : Type} (Z : σ → omegaImpVariable) :
    IsProbabilityMeasure (mapEqGtDefImp Z) := by
  unfold mapEqGtDefImp
  infer_instance

theorem fintypeImp21 : FintypeImpFinsetCoordIdxDependsOn := by
  intro σ _ Z Z' I π eqGt5 hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set CoordIdx) := fun _ _ e => funext fun α => eqGt5 α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set CoordIdx) := fun _ _ e => funext fun α => hZ' α e
  have m := measurable2 ⟨I, d⟩
  have m' := measurable2 ⟨I, d'⟩
  obtain ⟨g, hg, hoff⟩ := ModP.renaming_one_and_prOf d d' (ε := π) fun A => by
    have := abs_real_sub_real (mapEqGtDefImp Z) (mapEqGtDefImp Z') A
    rw [mapEqGtDefImp, mapEqGtDefImp, map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, pred_permuteDef g Z Z' π hoff⟩

theorem fintypeImp37 : FintypeImpLocImpLoc := by
  intro σ _ Z Z' π eqGt5 hZ' hπ
  obtain ⟨g, hg⟩ := real_abs_permute_ne (ModP.Loc.piProd eqGt5) (ModP.Loc.piProd hZ')
  exact ⟨g, pred_permuteDef g Z Z' π (hg.trans hπ)⟩

theorem locAnd8 : LocAndImpZero := by
  intro X x π hX hx
  have relAlgDef := NSEq21.loc_toInt2 x
  obtain ⟨g, hg⟩ := real_abs_permute_ne relAlgDef hX.1
  refine ⟨g, hg.trans ?_⟩
  refine (iSup_le_iSup_add _ (fn34 x) _).trans ?_
  rw [iSup_eq_iSup6 (fn34 x)]
  linarith [NSEq21.iSup_map_toInt_zero hx, hX.2]

theorem fintypeImp31 : FintypeImpExists := by
  intro σ _ Z Z' z π π' eqGt5 hZ'
  refine fintypeImp37 Z Z' (π + π') eqGt5.1 hZ'.1 ?_
  refine (iSup_le_iSup_add _ (Measure.pi fun α => fn34 (z α)) _).trans ?_
  rw [iSup_eq_iSup6 (Measure.pi fun α => fn34 (z α))]
  exact add_le_add eqGt5.2 hZ'.2

end ExplicitBounds2
