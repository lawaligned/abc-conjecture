module

public import Arithmetic.CoreLib.NSAux.DimOfEqMapEndEq
public import Arithmetic.CoreLib.MeasureFinIsFiniteMeasure.MeasureFinIsFiniteMeasure

@[expose] public section

open MeasureTheory
noncomputable section
namespace CoreLib.NSAux9
universe u
open LatticeSystem LatticeSystem.Sub FinSystem

variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {Ω : Type*} [MeasurableSpace Ω] (C : MeasureFinIsFiniteMeasure Ω (M.Sub Unit))

theorem mul_eq_and_mapEnd_of_exists_set : ∃ e : Set Ω → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.mapEnd (e E) ⊤ = C.cell E ∧ Sub.mapEnd (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  choose e he using fun E (hE : MeasurableSet E) => mul_eq_and_mapEnd (C.isCompl_cell hE)
  exact ⟨fun E => if hE : MeasurableSet E then e E hE else 0, fun E hE => by simpa only [hE, dite_true] using he E hE⟩

theorem eq206 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) {f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have part : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) → C.cell G ≤ oneComapCompLeft (f - g) ⊥ :=
    fun G hG s t x hx => mem_oneComap_one_iff.2 (mem_bot_sub_one_iff_eq_zero.2 (funext fun _ => sub_eq_zero.2 (h G hG s t x hx)))
  have fn230 : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → C.cell G ≤ oneComapCompLeft (f - g) ⊥ := fun G hG s => by
    rw [← Set.inter_union_compl G F, C.measurableSetImpMeasurableSetImpCell _ _ (hG.inter hF) (hG.inter hF.compl)]
    exact sup_le (part _ (hG.inter hF) (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans)
      (.inl Set.inter_subset_right)) (part _ (hG.inter hF.compl)
      (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans) (.inr Set.inter_subset_right))
  rw [← sub_eq_zero, ← top_sub_unit_mapEnd_eq_bot_iff, ← le_bot_iff, galoisConnection_mapEnd_eq_oneComap, ← (C.isCompl_cell hE).sup_eq_top]
  exact sup_le (fn230 E hE (.inl subset_rfl)) (fn230 _ hE.compl (.inr subset_rfl))

section Sec98
variable {C} {e : Set Ω → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.mapEnd (e E) ⊤ = C.cell E ∧ Sub.mapEnd (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem one_eq3 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ E) :
    (e E).1 (x ()) = x () :=
  one_eq2 (he E hE).1 ((he E hE).2.1.ge (C.le174 hG hE h.eventuallyLE hx)) ()

theorem one_eq_zero4 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ Eᶜ) :
    (e E).1 (x ()) = 0 :=
  one_eq_zero3 (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2.ge (C.le174 hG hE.compl h.eventuallyLE hx)) ()

theorem univ_eq_one2 : e Set.univ = 1 :=
  eq206 C .univ .univ fun G hG _ _ _ hx => one_eq3 he .univ hG hx G.subset_univ

theorem inter_eq_mul (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  refine eq206 C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  obtain t | t := t
  · rw [one_eq3 he hF hG hx t]
    obtain s | s := s
    · rw [one_eq3 he hE hG hx s, one_eq3 he (hE.inter hF) hG hx (Set.subset_inter s t)]
    · rw [one_eq_zero4 he hE hG hx s,
        one_eq_zero4 he (hE.inter hF) hG hx (s.trans (Set.compl_subset_compl.2 Set.inter_subset_left))]
  · rw [one_eq_zero4 he hF hG hx t, map_zero,
      one_eq_zero4 he (hE.inter hF) hG hx (t.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem union_eq_add (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) : e (E ∪ F) = e E + e F := by
  refine eq206 C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  obtain s | s := s
  · rw [one_eq3 he hE hG hx s, one_eq_zero4 he hF hG hx (s.trans h.subset_compl_right), add_zero,
      one_eq3 he (hE.union hF) hG hx (s.trans Set.subset_union_left)]
  · rw [one_eq_zero4 he hE hG hx s, zero_add]
    obtain t | t := t
    · rw [one_eq3 he hF hG hx t, one_eq3 he (hE.union hF) hG hx (t.trans Set.subset_union_right)]
    · rw [one_eq_zero4 he hF hG hx t, one_eq_zero4 he (hE.union hF) hG hx (Set.compl_union E F ▸ Set.subset_inter s t)]

theorem mapEnd_le_of_pred_iff (S : M.Sub Unit) : C.Pred37 S ↔ ∀ E, MeasurableSet E → Sub.mapEnd (e E) S ≤ S :=
  forall₂_congr fun E hE => by rw [mapEnd_le_iff_eq (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end Sec98

end CoreLib.NSAux9
