import Arithmetic.ExplicitBounds.OmegaImpVariable
import Arithmetic.CoreLib.ModP.ToInt
import Arithmetic.CoreLib.NSAbsFinEq.AbsExpLtAbs
import Arithmetic.CoreLib.ModP.CondProjEq
import Arithmetic.CoreLib.ModP.IsUniformPairedIffIsUniform

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq

def FintypeFinsetCoordIdx : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset CoordIdx) (w : τ → ℝ),
  ∃ (V : τ → omegaImpVariable) (I' : Finset CoordIdx), Disjoint I I' ∧ DependsOnSetCoordIdx V w I'

def FintypeImpFinsetCoordIdxImp : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → omegaImpVariable)
  (z : σ → ℝ) (π π' : ℝ) (V Y : τ → omegaImpVariable) (w N : τ → ℝ) (I I' : Finset CoordIdx),
  DependsOnSetCoordIdx V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set CoordIdx)) →
  (∀ α, DependsOn (Z α) (I : Set CoordIdx)) → LocAndISupMapEqEq Z z π → (∀ β, 0 ≤ N β) →
  prOf (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  LocAndISupMapEqEq (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w)
    (π + π' + ∑ β, 2 * N β / Real.exp (w β))

open Classical in
private theorem map_eq_gt_eq2 {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : Omega → ∀ β, NSAbsExpLt.box (w β)} (hE : ModP.IsUniform E) :
    eqGt12.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => fn34 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurable2 (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [NSAbsExpLt.eq_mem_box_card]
  by_cases hx : ∀ β, x β ∈ NSAbsExpLt.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : eqGt12.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem fintypeFinset : FintypeFinsetCoordIdx := by
  intro τ _ I w
  have : Nonempty (∀ β, NSAbsExpLt.box (w β)) := ⟨fun β => ⟨0, NSAbsExpLt.zero_mem_box _⟩⟩
  obtain ⟨E, J, hd, hE, x2⟩ := ModP.FintypeZeroIsValidImp.disjoint_and_isUniform_and (∀ β, NSAbsExpLt.box (w β)) I
  exact ⟨fun β ω => (E ω β : ℤ), J, hd,
    fun β _ _ h => congrArg (fun e => ((e β : NSAbsExpLt.box (w β)) : ℤ)) (x2 h),
    map_eq_gt_eq2 hE⟩

private theorem iSup_eq_gt_prod {α τ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] [Fintype τ] (μ : Measure (α × (τ → ℤ))) [IsProbabilityMeasure μ] (w N : τ → ℝ)
    (hN : ∀ β, 0 ≤ N β) :
    iSupSetAbs (((Measure.pi fun β => fn34 (w β)).prod μ).map fun c => (c.1 + c.2.2, c.2))
             ((Measure.pi fun β => fn34 (w β)).prod μ) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} := by
  refine iSup_prod_map_eq (Measure.pi fun β => fn34 (w β)) (Measure.pi fun β => fn34 (w β)) μ
    (fun v x => x + v.2) _
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v fn94 => ?_
  have e : (Measure.pi fun β => fn34 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (fn34 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β)
      fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (iSup_le_sum_iSup _ _).trans
    (Finset.sum_le_sum fun β _ => (iSup_map_add_le (w β) (v.2 β)).trans ?_)
  gcongr
  exact not_lt.1 fun h => fn94 ⟨β, h⟩

theorem fintypeImp35 : FintypeImpFinsetCoordIdxImp := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY eqGt5 hc hN h6
  set x2 : Omega → σ → ℤ := fun ω α => Z α ω
  set x3 : Omega → τ → ℤ := fun ω β => Y β ω
  set x4 : Omega → τ → ℤ := fun ω β => V β ω
  set P := Measure.pi fun β => fn34 (w β)
  set μ := eqGt12.map fun ω => (x2 ω, x3 ω)
  have d4 : DependsOn x2 (I : Set CoordIdx) := fun _ _ h => funext fun α => eqGt5 α h
  have d5 : DependsOn x3 (I : Set CoordIdx) := fun _ _ h => funext fun β => hY β h
  have d6 : DependsOn x4 (I' : Set CoordIdx) := fun _ _ h => funext fun β => hV.1 β h
  have dA : DependsOn (fun ω => (x2 ω, x3 ω)) (I : Set CoordIdx) := fun _ _ h =>
    Prod.ext (d4 h) (d5 h)
  have h8 : Loc fun ω => (x2 ω, x3 ω) := ⟨I, dA⟩
  have hind : eqGt12.map (fun ω => (x4 ω, (x2 ω, x3 ω))) = P.prod μ := by
    rw [(indepFun_eqGt (ModP.indep11 d6 dA hd.symm)).map_prod_eq_prod_map_map
      (measurable2 ⟨I', d6⟩).aemeasurable (measurable2 h8).aemeasurable]
    exact congrArg (·.prod μ) hV.2
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (ModP.Loc.paired ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2
  have h9 : Measurable fun ω => (x4 ω, (x2 ω, x3 ω)) :=
    measurable2 (ModP.Loc.paired ⟨I', d6⟩ h8)
  have e1 : mapEqGtDefImp (Sum.elim Z fun β ω => V β ω + Y β ω) =
      ((P.prod μ).map fun c => (c.1 + c.2.2, c.2)).map g := by
    rw [← hind, Measure.map_map Measurable.of_discrete h9,
      Measure.map_map Measurable.of_discrete (Measurable.of_discrete.comp h9)]
    unfold mapEqGtDefImp
    congr 1
    funext ω i
    cases i <;> rfl
  have e2 : (P.prod μ).map g = ((eqGt12.map x2).prod P).map h := by
    have h10 : eqGt12.map x2 = μ.map Prod.fst := by
      rw [Measure.map_map measurable_fst (measurable2 h8)]
      rfl
    have hfst := Measure.map_prod_map μ P measurable_fst measurable_id
    rw [Measure.map_id] at hfst
    rw [h10, hfst, ← Measure.prod_swap, Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have h11 : Measure.pi (fun i => fn34 (Sum.elim z w i)) =
      ((Measure.pi fun α => fn34 (z α)).prod P).map h := by
    rw [NSAbsExpLt.prod_map_eq_gt]
    congr 1
    funext i
    cases i <;> rfl
  have h4 := iSup_prod_le_iSup (eqGt12.map x2) (Measure.pi fun α => fn34 (z α)) P P
  rw [iSup_eq_zero2, add_zero] at h4
  have h14 : μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} ≤ π' := by
    rw [map_measureReal_apply (measurable2 h8) MeasurableSet.of_discrete]
    exact h6
  rw [e1, h11]
  calc _ ≤ _ := iSup_le_iSup_add _ ((P.prod μ).map g) _
    _ ≤ (∑ β, 2 * N β / Real.exp (w β) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|}) + π := by
      refine add_le_add ((iSup_map_le_iSup _ _ g).trans (iSup_eq_gt_prod μ w N hN)) ?_
      rw [e2]
      exact (iSup_map_le_iSup _ _ h).trans (h4.trans hc.2)
    _ ≤ _ := by linarith

end ExplicitBounds2
