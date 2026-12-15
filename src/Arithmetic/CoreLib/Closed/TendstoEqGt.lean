module

public import Arithmetic.CoreLib.Closed.AlongUnitEqGtOneEq
public import Arithmetic.CoreLib.AbsGenUnit.AbsGenEq

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace AbsGenUnit
variable {R : Type} [CommRing R] {A : Type}

theorem eval_eq_gt_eval {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → AbsGenUnit R A Unit)
    (B : AbsGenUnit R A ρ) : ∃ E : AbsGenUnit R A ρ, ∀ (M : LatticeSystem.{u} R) (U : A → M.Sub Unit),
      E.eval U = LatticeSystem.Sub.fn46 v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  unfold LatticeSystem.Sub.fn46
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨B, fun M U => by simp⟩
  | insert i s _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨((e i).oplus E).map (fromCols (of fun j _ => v j i) 1) (existsEq_fromCols_one_matrix2 _), fun M U => ?_⟩
    simp only [AbsGenUnit.eval]
    rw [LatticeSystem.Sub.oplus_map_fromCols_eq, LatticeSystem.Sub.map_one_matrix_eq, hE, Finset.sup_insert, sup_assoc]
    rfl
end AbsGenUnit

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem MemAndMemLeAnd.eq301 {s : Set (T.Sub ι)} (h : T.MemAndMemLeAnd s S) (h' : T.MemAndMemLeAnd s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem rel_powerOf_pow_ne (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.powerOf φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.rel_eq_rel8]
  exact rel_ne3 (window_mem3 φ hS) (powerOf_mem φ (T.mem_unit ι))

theorem tendsto_eq_gt8 {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toLatticeSystemRelFintypeSubImp.Eq7 l A fun _ => T.window φ S) : Tendsto (fun t => T.fn87 (A t) φ) l (𝓝 (T.fn87 S φ)) := by
  refine (ENNReal.tendsto_toReal (rel_powerOf_pow_ne hS φ)).comp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add_const (T.rel S (T.powerOf φ (T.o.pow ι))) h) (fun t => T.rel_le_rel7 (le t) _)
    fun t => (T.rel_le_rel_add_rel _ (T.window φ S) _).trans_eq ?_
  rw [window, T.rel_eq_rel8]

theorem eq_gt_eq_gt_eq_gt_window {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toLatticeSystemRelFintypeSubImp.Eq7 l (A i) fun _ => T.window φ (B i)) :
    T.toLatticeSystemRelFintypeSubImp.Eq7 l (fun t => LatticeSystem.Sub.fn46 v fun i => A i t) fun _ => T.window φ (LatticeSystem.Sub.fn46 v B) := by
  refine LatticeSystemRelFintypeSubImp.Eq7.eq_gt_sup_eq fun i hi => .aux244 (h i) (.of_forall fun t => ?_)
  refine le_trans (T.rel_le_rel3 _ ?_) (T.rel_le_rel6 (of fun j _ => v j i) _ _)
  rw [window, LatticeSystem.Sub.map3, ← powerOf_map_eq_powerOf_map φ _ mem54]
  exact sup_le_sup (Finset.le_sup (f := fun i => LatticeSystem.Sub.along (fun j => v j i) (B i)) hi)
    ((powerOf_le_powerOf_iff φ (T.fintypeMatrixMemMapMem _ _ mem54) mem54).2 (LatticeSystem.Sub.pow_map_le_pow _ _))

theorem pow_eq_rel_powerOf (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.fn87 (T.o.pow ι ⊓ S) φ = (T.rel S (T.powerOf φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  have le : T.powerOf φ (T.o.pow ι) ≤ T.o.pow ι := T.zeroLeImpFintypeMem φ hφ _ mem54
  have e := T.rel_add (inf_le_inf_left S le) (inf_le_left : S ⊓ T.o.pow ι ≤ S)
  have e' : T.rel (S ⊓ T.o.pow ι) (S ⊓ T.powerOf φ (T.o.pow ι)) = T.rel (T.o.pow ι ⊓ S) (T.powerOf φ (T.o.pow ι)) := by
    rw [inf_comm S (T.o.pow ι)]
    exact T.rel_eq_rel9 (by rw [← inf_assoc, inf_assoc _ S S, inf_idem])
  rw [T.fintypeSubRelEqRel, T.fintypeSubRelEqRel, e'] at e
  rw [e, ENNReal.toReal_add (rel_ne9 hS) (rel_powerOf_pow_ne ((T.C ι).inf_mem mem54 hS) φ), add_sub_cancel_left,
    fn87]
end Closed2

end CoreLib
