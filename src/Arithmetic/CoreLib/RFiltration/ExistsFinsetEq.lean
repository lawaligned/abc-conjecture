module

public import Arithmetic.CoreLib.RFiltration.RealIciEqStep
public import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
variable {L : Type*} [ValLattice L]

def recBotCoeTopStep (x : RFiltration L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem recBot_bot_eq_top (x : RFiltration L) : x.recBotCoeTopStep ⊥ = ⊤ := rfl
@[simp] theorem recBot_eq_step (x : RFiltration L) (a : ℝ) : x.recBotCoeTopStep a = x.step a := rfl
theorem antitone_recBot (x : RFiltration L) : Antitone x.recBotCoeTopStep := fun a b h => by
  induction a with
  | bot => exact le_top
  | coe a =>
    induction b with
    | bot => exact absurd h (by simp)
    | coe b => exact x.anti (WithBot.coe_le_coe.1 h)

def fn201 (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem bot_eq_univ : fn201 ⊥ = univ := eq_univ_of_forall fun _ => bot_le (α := WithBot ℝ)
@[simp] theorem eq_ici (a : ℝ) : fn201 a = Ici a := Set.ext fun _ => WithBot.coe_le_coe
theorem max_eq_inter (a b : WithBot ℝ) : fn201 (max a b) = fn201 a ∩ fn201 b :=
  Set.ext fun t => max_le_iff (c := (t : WithBot ℝ))
theorem measurableSet6 (a : WithBot ℝ) : MeasurableSet (fn201 a) := by
  induction a <;> simp

abbrev withBotDefAux := WithBot ℝ × WithBot ℝ
def aux22 (p : withBotDefAux) : Set (ℝ × ℝ) := fn201 p.1 ×ˢ fn201 p.2
def fn110 (x y : RFiltration L) (p : withBotDefAux) : L := x.recBotCoeTopStep p.1 ⊓ y.recBotCoeTopStep p.2

theorem measurableSet_aux (p : withBotDefAux) : MeasurableSet (aux22 p) := (measurableSet6 _).prod (measurableSet6 _)
theorem aux_eq_aux_inter (p q : withBotDefAux) : aux22 (p ⊔ q) = aux22 p ∩ aux22 q := by
  rw [aux22, aux22, aux22, prod_inter_prod, ← max_eq_inter, ← max_eq_inter]; rfl
theorem joint_real_eq_aux (x y : RFiltration L) (p : withBotDefAux) : (joint x y).real (aux22 p) = val (fn110 x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;> simp only [aux22, fn110, bot_eq_univ, eq_ici, recBot_bot_eq_top, recBot_eq_step, inf_top_eq,
    top_inf_eq, joint_real_ici_eq_step, joint_real_ici_univ, joint_real_univ_ici]
  rw [univ_prod_univ, joint_real_univ_eq, totalOf]

theorem sup_eq_sup_eq (x y : RFiltration L) (s t : Finset withBotDefAux) :
    s.sup (fn110 x y) ⊓ t.sup (fn110 x y) = (s ×ˢ t).sup fun q => fn110 x y (q.1 ⊔ q.2) :=
  sup_eq_gt_one_sup_eq_gt x.antitone_recBot y.antitone_recBot s t

theorem sup_eq_gt_eq (x y : RFiltration L) {J : Type*} (s : Finset J) (p : J → withBotDefAux) :
    val (s.sup fun j => fn110 x y (p j)) = (joint x y).real (⋃ j ∈ s, aux22 (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [ValLattice.val_bot]
  | insert j s _ ih =>
    have meet : (s.sup fun i => fn110 x y (p i)) ⊓ fn110 x y (p j) = s.sup fun i => fn110 x y (p i ⊔ p j) := by
      have := sup_eq_sup_eq x y (s.image p) {p j}
      rwa [Finset.sup_image, Finset.sup_singleton, Finset.product_singleton, Finset.sup_map, Finset.sup_image]
        at this
    have inter : (⋃ i ∈ s, aux22 (p i)) ∩ aux22 (p j) = ⋃ i ∈ s, aux22 (p i ⊔ p j) := by
      simp only [aux_eq_aux_inter, iUnion_inter]
    have h₁ := ModularVal.modular (s.sup fun i => fn110 x y (p i)) (fn110 x y (p j))
    have h₂ := measureReal_union_add_inter (μ := joint x y) (s := ⋃ i ∈ s, aux22 (p i)) (measurableSet_aux (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [meet, ih, ih, ← joint_real_eq_aux] at h₁
    rw [inter] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert, sup_comm, union_comm]
    linarith

def ExistsFinsetEq (x y : RFiltration L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset withBotDefAux, U = s.sup (fn110 x y) ∧ A = ⋃ p ∈ s, aux22 p

namespace ExistsFinsetEq
variable {x y : RFiltration L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem bot_bot : ExistsFinsetEq x y ⊥ ∅ := ⟨∅, rfl, by simp⟩
theorem existsFinset_aux (p : withBotDefAux) : ExistsFinsetEq x y (fn110 x y p) (aux22 p) := ⟨{p}, by simp, by simp⟩
theorem top : ExistsFinsetEq x y ⊤ univ := by simpa [fn110, aux22] using existsFinset_aux (x := x) (y := y) (⊥, ⊥)
theorem aux20 (h : ExistsFinsetEq x y U A) (h' : ExistsFinsetEq x y V B) : ExistsFinsetEq x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem aux41 (h : ExistsFinsetEq x y U A) (h' : ExistsFinsetEq x y V B) : ExistsFinsetEq x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun q => q.1 ⊔ q.2, ?_, ?_⟩
  · rw [sup_eq_sup_eq, Finset.sup_image]; rfl
  · rw [Finset.set_biUnion_finset_image]
    ext r
    simp only [aux_eq_aux_inter, mem_inter_iff, mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩ => ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩,
      fun ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩⟩
theorem eq105 (h : ExistsFinsetEq x y U A) : val U = (joint x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact sup_eq_gt_eq x y s id
theorem measurableSet2 (h : ExistsFinsetEq x y U A) : MeasurableSet A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact s.measurableSet_biUnion fun p _ => measurableSet_aux p
theorem mem61 (h : ExistsFinsetEq x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  have key : ∀ z : RFiltration L, (∀ a, z.step a ∈ 𝒜) → ∀ a, z.recBotCoeTopStep a ∈ 𝒜 := fun z hz a => by
    induction a with
    | bot => exact top
    | coe a => exact hz a
  exact Finset.sup_induction bot (fun _ a _ b => 𝒜.sup_mem a b) fun p _ => 𝒜.inf_mem (key x hx _) (key y hy _)
end ExistsFinsetEq

end RFiltration
end CoreLib
