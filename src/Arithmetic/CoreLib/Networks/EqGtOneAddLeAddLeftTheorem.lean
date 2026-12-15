module

public import Arithmetic.CoreLib.Networks.RelEqRel
public import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing
public import Arithmetic.CoreLib.Networks.RelImp

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSFn4

def relEqRel (M : LatticeSystemStrictFintypeSubRel.{0} ℚ) : RelImpGe (M.toLatticeSystem.Sub Unit) where
  rel := M.rel
  of_le := M.rel2
  inf := M.fintypeSubRelEqRel
  sup A B := by simpa only [LatticeSystem.Sub.map_one_matrix_eq, LatticeSystem.Sub.pullback_one_matrix_eq] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

section fn129
variable {C R : Type} [Preorder C] [Preorder R] {r r' : FintypeImpMatrix C R} {ι κ arg48 : Type}
  [Fintype ι] [Fintype κ] [Fintype arg48]

theorem eq_gt_one_eq_sup {M : LatticeSystem.{0} ℚ} (U : ι → M.Sub Unit) : fn86 (fun _ _ => 1) U = univ.sup U := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun i => (congrArg (LatticeSystem.Sub.map · (U i)) e).trans (LatticeSystem.Sub.map_one_matrix_eq _))

theorem eqGt_eq_gt_one_eq_inf {M : LatticeSystem.{0} ℚ} (K : κ → M.Sub Unit) : eqGt15 (fun _ _ => 1) K = univ.inf K := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun k => (congrArg (LatticeSystem.Sub.pullback · (K k)) e).trans (LatticeSystem.Sub.pullback_one_matrix_eq _))

theorem struct_unit_low2 (ρ : ZeroImpSubUnitImp r) (ρ' : ZeroImpSubUnitImp r') (b₀ : arg48 → R) (a : ι → C) (b : κ → R) :
    ρ.Struct58 ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := ZeroImpSubUnitImp.Struct58.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b (fun (_ : Unit) _ => 1) (fun _ _ => 1)
    (1 : Matrix Unit Unit ℚ)
  rwa [eq_gt_one_eq_sup, eq_gt_one_eq_sup, eqGt_eq_gt_one_eq_inf, eqGt_eq_gt_one_eq_inf, LatticeSystem.Sub.map_one_matrix_eq, LatticeSystem.Sub.map_one_matrix_eq, LatticeSystem.Sub.pow_unit_eq2,
    LatticeSystem.Sub.pow_unit_eq2] at h

theorem struct_unit_low3 (ρ : ZeroImpSubUnitImp r) (ρ' : ZeroImpSubUnitImp r') (b₀ : arg48 → R) (u : C) :
    ρ.Struct58 ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [ZeroImpSubUnitImp.high, ZeroImpSubUnitImp.low] using struct_unit_low2 ρ ρ' b₀ (fun _ : Unit => u) (Empty.elim : Empty → R)

theorem struct_unit_low (ρ : ZeroImpSubUnitImp r) (ρ' : ZeroImpSubUnitImp r') (b₀ : arg48 → R) (a : ι → C) (k : R) :
    ρ.Struct58 ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa [ZeroImpSubUnitImp.low] using struct_unit_low2 ρ ρ' b₀ a (fun _ : Unit => k)

theorem option_eq_gt_elim_eq (ρ : ZeroImpSubUnitImp r) (u : C) (a : ι → C) : ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a :=
  le_antisymm
    (Finset.sup_le fun o _ => o.rec le_sup_left fun i => le_sup_of_le_right (le_sup (f := ρ.U ∘ a) (mem_univ i)))
    (sup_le (le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ none))
      (Finset.sup_le fun i _ => le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ (some i))))

theorem low_option_eq_gt (ρ : ZeroImpSubUnitImp r) (k : R) (b : κ → R) : ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b :=
  le_antisymm (le_inf (inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ none))
      (Finset.le_inf fun i _ => inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ (some i))))
    (Finset.le_inf fun o _ => o.rec inf_le_left fun i => inf_le_of_right_le (inf_le (mem_univ i)))

theorem eq310 (ρ : ZeroImpSubUnitImp r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [ZeroImpSubUnitImp.high, Finset.univ_fin2]

theorem low_eq (ρ : ZeroImpSubUnitImp r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [ZeroImpSubUnitImp.low, Finset.univ_fin2]

theorem zero_le39 (r : FintypeImpMatrix C R) (b : κ → R) (a : ι → C) : 0 ≤ r.fn47 b a := NNReal.coe_nonneg _

theorem option_eq_gt_elim3 (ρ : ZeroImpSubUnitImp r) (b : κ → R) (a : ι → C) (i : ι) :
    r.fn47 b (fun o : Option ι => o.elim (a i) a) = r.fn47 b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.rel_low_eq _ _).symm.trans (Eq.trans ?_ (ρ.rel_low_eq _ _)))
  rw [option_eq_gt_elim_eq, sup_eq_right.2 (show ρ.U (a i) ≤ ρ.high a from le_sup (f := ρ.U ∘ a) (mem_univ i))]

theorem option_eq_gt_elim4 (ρ : ZeroImpSubUnitImp r) (b : κ → R) (a : ι → C) (k : κ) :
    r.fn47 (fun o : Option κ => o.elim (b k) b) a = r.fn47 b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.rel_low_eq _ _).symm.trans (Eq.trans ?_ (ρ.rel_low_eq _ _)))
  rw [low_option_eq_gt, inf_eq_right.2 (show ρ.low b ≤ ρ.K (b k) from inf_le (mem_univ k))]

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : ZeroImpSubUnitImp r) (ρ' : ZeroImpSubUnitImp r')
include hN

theorem rel_low_eq_rel (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have word : ∀ {r : FintypeImpMatrix C R} (ρ : ZeroImpSubUnitImp r),
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) =
        ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b))
          (ρ.U u ⊔ ρ.low b ⊔ (ρ.high ![u₀, u] ⊓ ρ.K k ⊔ ρ.low b)) := fun ρ =>
    (relEqRel ρ.M).rel_eq_rel3
      (inf_le_left.trans (sup_le_sup_right (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 0)) _))
      (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 1)) ((inf_le (mem_univ i)).trans (ρ.monotone4 hi))
  rw [word, word, ZeroImpSubUnitImp.Struct58.rel_eq_rel12 hN ((struct_unit_low3 ρ ρ' b u₀).inf (struct_unit_low3 ρ ρ' b u₁))
    ((struct_unit_low3 ρ ρ' b u).sup (struct_unit_low ρ ρ' b _ k)), ENNReal.coe_one, one_mul]

theorem rel_eq_rel4 (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  let b : Unit → R := fun _ => k₀
  have word : ∀ {r : FintypeImpMatrix C R} (ρ : ZeroImpSubUnitImp r),
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) =
        ρ.M.rel (ρ.high (fun _ : Unit => u) ⊓ ρ.K k ⊔ ρ.low b)
          ((ρ.high a ⊓ ρ.K k₀ ⊔ ρ.low b) ⊔ (ρ.high a ⊓ ρ.K k₁ ⊔ ρ.low b)) := fun ρ => by
    have e : ρ.high (fun _ : Unit => u) = ρ.U u := by simp [ZeroImpSubUnitImp.high]
    rw [e, ← sup_sup_distrib_right, inf_comm (ρ.U u), inf_comm (ρ.high a), inf_comm (ρ.high a)]
    exact (relEqRel ρ.M).rel_eq_rel10 (S := ρ.high a)
      (inf_le_right.trans ((ρ.monotone10 hi).trans (le_sup (f := ρ.U ∘ a) (mem_univ i))))
      (sup_le inf_le_right inf_le_right) (le_sup_of_le_left (inf_le_inf_right _ (inf_le (mem_univ ()))))
  rw [word, word, ZeroImpSubUnitImp.Struct58.rel_eq_rel12 hN (struct_unit_low ρ ρ' b _ k) ((struct_unit_low ρ ρ' b a k₀).sup (struct_unit_low ρ ρ' b a k₁)),
    ENNReal.coe_one, one_mul]
end fn129

def eqGtOneAdd_le_add_leftTheorem (C : Type) (c : ℝ) : Tag C →o Tag C := ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem sub_eq_sub4 {C : Type} (c : ℝ) (t : Tag C) : (t.up c).sub6 = t.sub6.up (-c) := Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : FintypeImpTagNamespace C R} (h : r.Struct55) (ρ : ZeroImpSubUnitImp r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem pull_eqGt_eq_one (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (eqGtOneAdd_le_add_leftTheorem C c) (eqGtOneAdd_le_add_leftTheorem R c)).N b a m = 1 * r.N b a m := by
  refine NNReal.eq ?_
  change (r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m : ℝ) = _
  rw [h.col, h.row, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, one_mul]

theorem rel_comp_low_eq (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) = .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_low_eq, ρ.rel_low_eq, ← ENNReal.ofReal_mul (Real.exp_pos c).le]
  exact congrArg _ (h.col _ _ _ _)

theorem rel_low_comp_eq (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) = .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.rel_low_eq, ρ.rel_low_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row _ _ _ _)

end CoreLib.Networks.NSFn4
