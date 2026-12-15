module

public import Arithmetic.CoreLib.NSAbsFinEq.UniformOnIcoZero

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSPred7
open UltrafilterFilterLeAtTopImp

theorem eq170 {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g :=
  (IsBigO.of_bound' (h.mono fun i hi => by
    rw [Real.norm_of_nonneg (h0 i)]; exact hi.trans (le_abs_self _))).trans ha

variable {R : UltrafilterFilterLeAtTopImp} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem eqFilter_eq_gt_div (C : ℝ) : R.EqFilterEq fun i => C / R.J i := by
  simpa only [mul_one_div, EqFilterEq] using (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C

theorem zero_lt7 : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i := tendsto_filter_atTop.eventually_gt_atTop 0

theorem eqFilter_eq_gt_mul {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.EqFilterEq fun i => 2 * u i / Real.exp (z i) := by
  refine eq170 (eqFilter_eq_gt_div 2) (fun i => by positivity) ?_
  filter_upwards [hu, zero_lt7] with i h tendstoAtTop
  rw [div_le_div_iff₀ (Real.exp_pos _) tendstoAtTop]
  linarith

theorem map_eq_map_eq {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : Omega → α}
    (l : Loc Z) (f : α → β) : (eqGt12.map Z).map f = eqGt12.map fun ω => f (Z ω) :=
  Measure.map_map Measurable.of_discrete (measurable2 l)

theorem iSup_map_eq_gt_map_le_iSup {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : Omega → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    iSupSetAbs (eqGt12.map fun ω => f (Z ω)) (p.map f) ≤ iSupSetAbs (eqGt12.map Z) p := by
  rw [← map_eq_map_eq l]
  exact iSup_map_le_iSup _ _ _

theorem iSup_map_unit_eq {Z : Omega → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    iSupSetAbs (eqGt12.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = iSupSetAbs (eqGt12.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  refine le_antisymm ?_ ?_
  · have h := iSup_map_eq_gt_map_le_iSup l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rwa [e.symm.map_eq] at h
  · have h := iSup_map_eq_gt_map_le_iSup (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rwa [e.map_eq] at h

theorem pred_iff_loc_and_and {Z : impOmegaImp} {z} : R.Pred45 Z z ↔
    (∀ i, Loc (Z i)) ∧ R.FilterLeAnd z ∧ R.EqFilterEq fun i => iSupSetAbs (eqGt12.map (Z i)) (fn34 (z i)) := by
  constructor
  · rintro ⟨l, hz, h⟩
    exact ⟨l (), hz (), by simpa only [iSup_map_unit_eq (l () _)] using h⟩
  · rintro ⟨l, hz, h⟩
    exact ⟨fun _ => l, fun _ => hz, by simpa only [iSup_map_unit_eq (l _)] using h⟩

def Pred58 (R : UltrafilterFilterLeAtTopImp) (Z : impOmegaImp) (z : ℕ → ℝ) (V : τ → impOmegaImp) : Prop :=
  R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω => (Z i ω, fun β => V β i ω)) ((fn34 (z i)).prod (eqGt12.map fun ω β => V β i ω))

theorem pred49 {Z : impOmegaImp} {z} {V : τ → impOmegaImp} (h : R.Pred45 Z z) (hi : R.EqFilterEqGt Z V) : Pred58 R Z z V := by
  refine eq170 (hi.add (pred_iff_loc_and_and.1 h).2.2) (fun _ => zero_le_iSup3 _ _) (Eventually.of_forall fun i => ?_)
  refine (iSup_le_iSup_add _ ((eqGt12.map (Z i)).prod (eqGt12.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  simpa using iSup_prod_le_iSup (eqGt12.map (Z i)) (fn34 (z i)) (eqGt12.map fun ω β => V β i ω) (eqGt12.map fun ω β => V β i ω)

theorem Pred58.pred_and_eqFilter {Z : impOmegaImp} {z} {V : τ → impOmegaImp} (h : Pred58 R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.FilterLeAnd z) : R.Pred45 Z z ∧ R.EqFilterEqGt Z V := by
  have h₁ : R.EqFilterEq fun i => iSupSetAbs (eqGt12.map (Z i)) (fn34 (z i)) := by
    refine eq170 h (fun _ => zero_le_iSup3 _ _) (Eventually.of_forall fun i => ?_)
    have := iSup_map_eq_gt_map_le_iSup ((l i).paired (ModP.Loc.piProd fun β => l' β i)) Prod.fst
      ((fn34 (z i)).prod (eqGt12.map fun ω β => V β i ω))
    rwa [Measure.map_fst_prod, measure_univ, one_smul] at this
  refine ⟨pred_iff_loc_and_and.2 ⟨l, hz, h₁⟩,
    eq170 (IsBigO.add h h₁) (fun _ => zero_le_iSup3 _ _) (Eventually.of_forall fun i => ?_)⟩
  refine (iSup_le_iSup_add _ ((fn34 (z i)).prod (eqGt12.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  rw [iSup_eq_iSup6 (eqGt12.map (Z i))]
  simpa using iSup_prod_le_iSup (fn34 (z i)) (eqGt12.map (Z i)) (eqGt12.map fun ω β => V β i ω) (eqGt12.map fun ω β => V β i ω)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem iSup_map_eq_gt_add_prod_map {Z : Omega → ℤ} {V : Omega → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    iSupSetAbs (eqGt12.map fun ω => (Z ω + f (V ω), V ω)) ((fn34 z).prod (eqGt12.map V)) ≤
      iSupSetAbs (eqGt12.map fun ω => (Z ω, V ω)) ((fn34 z).prod (eqGt12.map V)) +
        (2 * |N| / Real.exp z + eqGt12.real {ω | N < |(f (V ω) : ℝ)|}) := by
  refine (iSup_le_iSup_add _ _ _).trans (add_le_add
    (iSup_map_eq_gt_map_le_iSup (l.paired l') (fun c => (c.1 + f c.2, c.2)) ((fn34 z).prod (eqGt12.map V))) ?_)
  refine (iSup_prod_map_eq (fn34 z) (fn34 z) (eqGt12.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
    (ε := 2 * |N| / Real.exp z) (by positivity) fun v fn94 => ?_).trans ?_
  · refine (iSup_map_add_le z (f v)).trans ?_
    have hN : |(f v : ℝ)| ≤ |N| := (not_lt.1 fn94).trans (le_abs_self _)
    gcongr
  · rw [map_measureReal_apply (measurable2 l') MeasurableSet.of_discrete]
    rfl

theorem iSup_map_eq_gt_prod_map_le {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : Omega → α} {V : Omega → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    iSupSetAbs (eqGt12.map fun ω => (f (Z ω), V ω)) (p'.prod (eqGt12.map V)) ≤
      iSupSetAbs (eqGt12.map fun ω => (Z ω, V ω)) (p.prod (eqGt12.map V)) + iSupSetAbs (p.map f) p' := by
  refine (iSup_le_iSup_add _ _ _).trans (add_le_add (iSup_map_eq_gt_map_le_iSup (l.paired l') (Prod.map f id) (p.prod (eqGt12.map V))) ?_)
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using iSup_prod_le_iSup (p.map f) p' (eqGt12.map V) (eqGt12.map V)

theorem iSup_map_eq_gt3 {W X : Omega → ℤ} {V : Omega → β} (l2 : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) eqGt12) :
    iSupSetAbs (eqGt12.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((subLogProd x Q).prod (eqGt12.map V)) ≤
      (iSupSetAbs (eqGt12.map W) (fn34 x) + 2 * Q / Real.exp x) +
        (iSupSetAbs (eqGt12.map fun ω => (X ω, V ω)) ((fn34 x).prod (eqGt12.map V)) + 2 * Q / Real.exp x) := by
  have := isProbabilityMeasure_uniformOn2 (u := Q) (by exact_mod_cast hQ)
  have h6 : Loc fun ω => W ω / (Q : ℤ) := l2.comp (· / (Q : ℤ))
  have h8 : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).paired l'
  have hi' : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) eqGt12 :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have h₁ := iSup_map_eq_gt_map_le_iSup (h6.paired h8) MeasurableEquiv.prodAssoc.symm
    ((fn34 (x - Real.log Q)).prod ((uniformOnIcoZero Q).prod (eqGt12.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at h₁
  refine le_trans h₁ ?_
  rw [show eqGt12.map (ModP.paired _ _) = _ from hi'.map_prod_eq_prod_map_map (measurable2 h6).aemeasurable
    (measurable2 h8).aemeasurable]
  refine (iSup_prod_le_iSup _ _ _ _).trans (add_le_add ?_ ?_)
  · exact (iSup_le_iSup_add _ _ _).trans (add_le_add (iSup_map_eq_gt_map_le_iSup l2 (· / (Q : ℤ)) _) (iSup_map_eq_gt_div_sub_log x hQ))
  · exact (iSup_map_eq_gt_prod_map_le l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (iSup_map_eq_gt_mod_uniformOn_le x hQ))
end Index

theorem locAnd4 {X Y : impOmegaImp} {x y} (hX : R.Pred45 X x) (hY : R.Pred45 Y y) (h : R.EqFilterEqGt X fun _ : Unit => Y) :
    R.LocAndFilterLe ![X, Y] ![x, y] := by
  have := (LocAndFilterLe.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end CoreLib.NSAbsFinEq.NSPred7
