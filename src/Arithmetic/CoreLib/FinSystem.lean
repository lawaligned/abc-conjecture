module

public import Arithmetic.CoreLib.LatticeSystem.MapLeMap

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

structure LatticeSystemRelFintypeSubImp (R : Type) [CommRing R] extends LatticeSystem.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], toLatticeSystem.Sub ι → toLatticeSystem.Sub ι → ℝ≥0∞
  rel2 : ∀ {ι} [Fintype ι] {A B : toLatticeSystem.Sub ι}, A ≤ B → rel A B = 0
  fintypeSubRelEqRel : ∀ {ι} [Fintype ι] (A B : toLatticeSystem.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : toLatticeSystem.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : toLatticeSystem.Sub ι) (B : toLatticeSystem.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.pullback t)

structure LatticeSystemRelFintypeSubImp.CompleteVarieties {R : Type} [CommRing R] (M : LatticeSystemRelFintypeSubImp.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.toLatticeSystem.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.toLatticeSystem.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

structure LatticeSystemStrictFintypeSubRel (R : Type) [CommRing R] extends LatticeSystemRelFintypeSubImp.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : toLatticeSystem.Sub ι}, rel A B = 0 → A ≤ B
  complete : toLatticeSystemRelFintypeSubImp.CompleteVarieties

structure FinSystem (R : Type) [CommRing R] extends LatticeSystemStrictFintypeSubRel.{u} R where
  fin : rel (⊤ : toLatticeSystem.Sub Unit) ⊥ ≠ ∞

structure FintypeSubLe {R : Type} [CommRing R] (M : LatticeSystem.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where
  rel2 : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0
  fintypeSubRelEqRel : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.pullback t)
@[reducible] def LatticeSystemRelFintypeSubImp.ofData {R : Type} [CommRing R] (M : LatticeSystem.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : FintypeSubLe M rel) : LatticeSystemRelFintypeSubImp.{u} R where
  toLatticeSystem := M
  rel := rel
  rel2 := h.rel2
  fintypeSubRelEqRel := h.fintypeSubRelEqRel
  rel_add := h.rel_add
  rel_map := h.rel_map
structure StrictFintypeSub {R : Type} [CommRing R] (M : LatticeSystemRelFintypeSubImp.{u} R) : Prop where
  strict : ∀ {ι} [Fintype ι] {A B : M.toLatticeSystem.Sub ι}, M.rel A B = 0 → A ≤ B
  complete : M.CompleteVarieties
  fin : M.rel (⊤ : M.toLatticeSystem.Sub Unit) ⊥ ≠ ∞
@[reducible] def FinSystem.ofData {R : Type} [CommRing R] (M : LatticeSystemRelFintypeSubImp.{u} R) (h : StrictFintypeSub M) : FinSystem.{u} R where
  toLatticeSystemRelFintypeSubImp := M
  strict := h.strict
  complete := h.complete
  fin := h.fin

end CoreLib
