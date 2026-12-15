module

public import Arithmetic.CoreLib.RFiltration.IndicInvIciStep
public import Arithmetic.CoreLib.RFiltration.DistAuxEqDist

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.RFiltration
open MetricCone
namespace Flat
variable {L : Type*} [ValLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : RFiltration L} {A B : Set Ω} {S T : L}

theorem Indic.eq301 (hS : Φ.Indic A S) (hT : Φ.Indic A T) : S = T := le_antisymm (hS.mono hT subset_rfl) (hT.mono hS subset_rfl)

theorem Indic.congr (hS : Φ.Indic A S) (h : A = B) : Φ.Indic B S := h ▸ hS

theorem opposite2 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : Opposite x y := by
  have := Φ.add hx hy
  simp only [add_neg_cancel] at this
  exact eq301 this Φ.trivObj

theorem pred5 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : Pred64 x y z := by
  rw [(opposite2 hx hy).eq_pred_iff, Φ.inner__eq hz hx, Φ.inner__eq hz hy]
  simp only [mul_neg, integral_neg, add_neg_cancel]

theorem eq_gt_sub (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : Opposite x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨u, hu⟩ := Φ.ex (Φ.field91 hx).neg (Φ.memLp hx).neg
  rwa [(opposite2 hx hu).eq315 h (pred5 hx hu hy)]

variable [IsFiniteMeasure ν]
theorem indic_empty_bot (Φ : Flat L ν) : Φ.Indic ∅ ⊥ := by
  obtain ⟨S, hS⟩ := Φ.indic2 .empty
  rwa [← ValLattice.eq_bot6 (a := S) (by rw [hS.eq105, measureReal_empty])]

theorem indic_univ_top (Φ : Flat L ν) : Φ.Indic univ ⊤ := by
  obtain ⟨S, hS⟩ := Φ.indic2 .univ
  rwa [← ValLattice.eq_top6 (a := S) (by rw [hS.eq105, Φ.real_univ_eq])]

theorem Indic.sup2 {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L} (h : ∀ j ∈ s, Φ.Indic (E j) (U j)) :
    Φ.Indic (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.indic_empty_bot
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact (h j (Finset.mem_insert_self j s)).aux20 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Indic.isCompl5 (hS : Φ.Indic A S) (hT : Φ.Indic Aᶜ T) : IsCompl S T :=
  ⟨disjoint_iff.2 (((hS.aux41 hT).congr (inter_compl_self A)).eq301 Φ.indic_empty_bot),
    codisjoint_iff.2 (((hS.aux20 hT).congr (union_compl_self A)).eq301 Φ.indic_univ_top)⟩

theorem Indic.split {U : L} (hS : Φ.Indic A S) (hT : Φ.Indic Aᶜ T) (hU : Φ.Indic B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  hU.eq301 (((hU.aux41 hS).aux20 (hU.aux41 hT)).congr (inter_union_compl B A))

theorem rep2 (hf : Measurable f) (h2 : MemLp f 2 ν) (h : ∀ a, Φ.Indic (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨u, hu⟩ := Φ.ex hf h2
  rwa [show x = u from RFiltration.ext (funext fun a => (h a).eq301 (indic_inv_ici_step hu a))]

theorem aux30 (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.aux30 c) :=
  rep2 ((Φ.field91 hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a =>
    (indic_inv_ici_step hx (a - c)).congr (by ext ω; simp)
end Flat

theorem Struct48.rep_and_rep_eq {L : Type*} [ValLattice L] {J : Type} [Fintype J] {x x' : J → RFiltration L} (h : Struct48 x x') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν) (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have H : Struct48 (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · cases j with
      | inl j => exact h.opposite2 j
      | inr j => exact (h.opposite2 j).symm
    · rcases i with i | i <;> rcases j with j | j
      exacts [h.pred5 i j, (h.pred5 i j).symm, (h.pred5 i j).imp Pred64.symm Pred64.symm,
        (h.pred5 i j).symm.imp Pred64.symm Pred64.symm]
  obtain ⟨ν, fin, Φ, rep⟩ := H.aux349
  exact ⟨_, _, ν, fin, Φ, fun j ω => ω (.inl j), fun j =>
    ⟨rep (.inl j), Flat.eq_gt_sub (rep (.inl j)) (rep (.inr j)) (h.opposite2 j)⟩⟩

end CoreLib.RFiltration
