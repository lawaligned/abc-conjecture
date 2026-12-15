module

public import Arithmetic.CoreLib.JetTheory.MeasurableSetInvRange

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace CoreLib.JetTheory.NSClosed
variable {K : Type} [Field K] {X : Type} [m2 : MeasurableSpace X]

structure Closed2 (P : (X → K) → Prop) : Prop where
  one : P 1
  add : ∀ f g, MeasurableSetInvRange f → MeasurableSetInvRange g → P f → P g → P (f + g)
  mul : ∀ f g, MeasurableSetInvRange f → MeasurableSetInvRange g → P f → P g → P (f * g)
  smul : ∀ (c : K) f, MeasurableSetInvRange f → P f → P (c • f)
  lim : ∀ f (g : ℕ → X → K), MeasurableSetInvRange f → (∀ n, MeasurableSetInvRange (g n)) → (∀ n, P (g n)) → (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace Closed2
variable {P : (X → K) → Prop} (h : Closed2 P) {E F : Set X}
include h

theorem trivObj : P 0 := by simpa using h.smul 0 1 (MeasurableSetInvRange.const 1) h.one

theorem aux169 (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have simp := MeasurableSetInvRange.indicator2 (K := K) hE
  have := h.add _ _ (MeasurableSetInvRange.const 1) (simp.map ((-1 : K) • ·)) h.one (h.smul (-1) _ simp pE)
  rwa [Set.indicator_compl, sub_eq_add_neg, ← neg_one_smul K]

theorem inter2 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (p3 : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.indicator2 hE) (.indicator2 hF) pE p3

theorem union2 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (p3 : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  rw [← compl_compl (E ∪ F), Set.compl_union]
  exact h.aux169 (hE.compl.inter hF.compl) (h.inter2 hE.compl hF.compl (h.aux169 hE pE) (h.aux169 hF p3))

theorem aux138 {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have field91 : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  refine h.lim _ (fun n => (Set.accumulate E n).indicator 1) (.indicator2 (.iUnion hE)) (fun n => .indicator2 (field91 n))
    (fun n => ?_) fun x => ?_
  · induction n with
    | zero => simpa using pE 0
    | succ n ih => rw [Set.accumulate_succ]; exact h.union2 (field91 n) (hE _) ih (pE _)
  · by_cases hx : x ∈ ⋃ n, E n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_accumulate.2 ⟨k, hn, hk⟩)]
    · refine .of_forall fun n => ?_
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hn => hx (Set.accumulate_subset_iUnion n hn)]

theorem indicator2 {𝒢 : Set (Set X)} (gen : m2 = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) := by
  have field91 : ∀ {E}, MeasurableSet[.generateFrom 𝒢] E → MeasurableSet E := fun hE => gen.ge _ hE
  replace hE : MeasurableSet[.generateFrom 𝒢] E := gen.le _ hE
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC E hE _ => exact basic E hE
  | empty => simpa [Pi.zero_def] using h.trivObj
  | compl E hE ih => exact h.aux169 (field91 hE) ih
  | iUnion E hE ih => exact h.aux138 (fun n => field91 (hE n)) ih

theorem aux215 (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : MeasurableSetInvRange f) (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using h.trivObj
  | insert c s hc ih =>
    have simp := MeasurableSetInvRange.indicator2 (K := K) (hf.field91 c)
    convert h.add _ _ (simp.map (c • ·)) (hf.map _) (h.smul c _ simp (ind _ (hf.field91 c))) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : m2 = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1)) {f : X → K}
    (hf : MeasurableSetInvRange f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.abs3.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => (((Finset.range n).image c : Finset K) : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.aux215 (fun _ => h.indicator2 gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ ⟨x, rfl⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem (by simpa using ⟨k, hn, hk⟩) _
end Closed2

theorem Closed2.aux109 {P : (ℝ → K) → Prop} (h : Closed2 P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : MeasurableSetInvRange f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.inter2 measurableSet_Ici measurableSet_Ici.compl (basic a ha) (h.aux169 measurableSet_Ici (basic b hb))

theorem tendsto_eq_gt_variableImp {M : FinSystem.{0} K} (C : MeasureFinIsFiniteMeasure X (M.Sub Unit)) {f : X → K} {g : ℕ → X → K} (hf : MeasurableSetInvRange f)
    (hg : ∀ n, MeasurableSetInvRange (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => FinSystem.fn262 (variableImpTheorem C (g n) - variableImpTheorem C f)) atTop (𝓝 0) := by
  have := C.fin
  have field91 : ∀ n, MeasurableSet {x | g n x ≠ f x} := fun n => by
    simpa [Set.preimage] using ((hg n).map₂ hf (· ≠ ·)).field91 True
  have zero := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν field91
    fun x => (lim x).mono fun n hn => by simp [hn]
  rw [measure_empty] at zero
  simp only [variableImp_sub_variableImp_eq (hg _) hf]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp zero

end CoreLib.JetTheory.NSClosed
