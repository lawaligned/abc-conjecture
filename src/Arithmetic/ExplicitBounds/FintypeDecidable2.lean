import Arithmetic.ExplicitBounds.OmegaImpVariable
import Arithmetic.CoreLib.ModP.ToInt
import Arithmetic.CoreLib.ModP.DependsOnSetCoordIdxIff
import Arithmetic.CoreLib.NSAbsFinEq.UniformOnIcoZero
import Arithmetic.CoreLib.NSAbsFinEq.AbsExpLtAbs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.UniformSpace.Uniformizable

open MeasureTheory
noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq

def FintypeDecidableEqImpDependsOnSet : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → omegaImpVariable)
  (z : σ → ℝ) (π : ℝ), LocAndISupMapEqEq Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    LocAndISupMapEqEq (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z
      (π + 2 * N / Real.exp (z α))

def FintypeDecidableEqImpNeImp : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → omegaImpVariable)
  (z : σ → ℝ) (π : ℝ), LocAndISupMapEqEq Z z π → ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ,
  LocAndISupMapEqEq (updateEqGt Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

private theorem iSup_le_iSup_map {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B] (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : A ≃ B) :
    iSupSetAbs μ ν ≤ iSupSetAbs (μ.map e) (ν.map e) := by
  simpa [Measure.map_map Measurable.of_discrete Measurable.of_discrete] using
    iSup_map_le_iSup (μ.map e) (ν.map e) e.symm

private theorem eq_gt_map_funSplitAt {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → ℝ)
    (α : σ) : (Measure.pi fun β => fn34 (z β)).map (Equiv.funSplitAt α ℤ) =
      (fn34 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => fn34 (z b)) := by
  have h := NSAbsExpLt.map_eq_gt_eq (fun β => fn34 (z β)) α (Subtype.val : {b // b ≠ α} → σ)
    fun b => b.2
  have h' : (Measure.pi fun β => fn34 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => fn34 (z b) :=
    NSAbsExpLt.map_eq_gt_eq_gt _ (Function.Embedding.subtype _)
  rw [(measurePreserving_eval (fun β => fn34 (z β)) α).map_eq, h'] at h
  exact h

private theorem eq_gt_real_abs {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => fn34 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => fn34 (w b)) (NSAbsExpLt.abs_exp_lt_abs (w b))]
  simp

theorem fintypeDecidable15 : FintypeDecidableEqImpDependsOnSet := by
  intro σ _ _ Z z π h α f hf N hN
  have h6 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  set P := Measure.pi fun β => fn34 (z β)
  set s := Equiv.funSplitAt α ℤ
  set g : (σ → ℤ) → σ → ℤ := fun v => Function.update v α (v α + f v)
  refine ⟨fun β => ?_, ?_⟩
  · rcases eq_or_ne β α with rfl | hβ
    · rw [Function.update_self]
      exact (ModP.Loc.piProd h.1).comp fun v : σ → ℤ => v β + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hl := measurable_eq_gt2 h.1
  have h8 : mapEqGtDefImp (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (mapEqGtDefImp Z).map g := by
    rw [mapEqGtDefImp, mapEqGtDefImp, Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    rcases eq_or_ne β α with rfl | hβ <;> simp [g, *]
  have hshift : iSupSetAbs (P.map g) P ≤ 2 * N / Real.exp (z α) := by
    have hsg : (P.map g).map s = (P.map s).map fun c => (c.1 + f (s.symm (0, c.2)), c.2) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext v
      refine Prod.ext ?_ (funext fun b => ?_)
      · simp only [Function.comp_apply, g, s, Equiv.funSplitAt_apply, Function.update_self]
        congr 1
        refine hf fun β hβ => ?_
        simp [Set.mem_compl_singleton_iff.mp hβ]
      · simp [g, s, Function.update_of_ne b.2]
    refine (iSup_le_iSup_map _ _ s).trans ?_
    rw [hsg, eq_gt_map_funSplitAt]
    have hs := iSup_prod_map_eq (fn34 (z α)) (fn34 (z α))
      (Measure.pi fun b : {b // b ≠ α} => fn34 (z b)) (fun w x => x + f (s.symm (0, w)))
      {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) fun w hw => by
        refine (iSup_map_add_le (z α) _).trans ?_
        gcongr
        refine hN _ fun β => ?_
        rcases eq_or_ne β α with rfl | hβ
        · simp [s, (Real.exp_pos _).le]
        · simpa [s, hβ] using not_lt.1 fun hb => hw ⟨⟨β, hβ⟩, hb⟩
    rwa [eq_gt_real_abs, add_zero] at hs
  have : IsProbabilityMeasure (mapEqGtDefImp Z) := by unfold mapEqGtDefImp; infer_instance
  rw [h8]
  exact (iSup_le_iSup_add _ _ _).trans (add_le_add ((iSup_map_le_iSup _ _ _).trans h.2) hshift)

theorem fintypeDecidable20 : FintypeDecidableEqImpNeImp := by
  intro σ _ _ Z z π h α γ h6 χ
  have key := fintypeDecidable15 Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr h6.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) fun v fn94 => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (fn94 γ) (abs_nonneg _)
  rw [Real.exp_sub, ← mul_div_assoc, mul_assoc]
  simpa [updateEqGt] using key

end ExplicitBounds2
