module

public import Arithmetic.CoreLib.Networks.GaussianRealZeroOne
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.EqGtSupEq
import Arithmetic.CoreLib.Networks.NonemptyZeroImp3
import Arithmetic.CoreLib.Networks.EqGtOneAddLeAddLeftTheorem
import Arithmetic.CoreLib.Networks.HeightFnRealIciEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSPred4

variable {C R J : Type}

def mapEqGt (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem mapEq_eq (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) : mapEqGt p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

private theorem low_unit_eq_gt_eq [Preorder C] [Preorder R] {r : FintypeImpMatrix C R} (ρ : ZeroImpSubUnitImp r) (k : R) :
    ρ.low (fun _ : Unit => k) = ρ.K k := by simp [ZeroImpSubUnitImp.low]

theorem pull_mapEq_zero_eq {r : FintypeImpTagNamespace C R} (ρ : ZeroImpSubUnitImp r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J) (c b : ℝ) :
    (ρ.pull (mapEqGt pc) (mapEqGt pr)).zero3 ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.zero3 ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  have h6 : {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} =
      {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y.toNNReal, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} :=
    Set.ext fun A => exists_congr fun y => and_congr_right fun hy => by rw [Real.coe_toNNReal y hy]
  have h8 := ρ.isGLB_abs_exists_ge_zero_eq_sub ⟨pr j₀ 0, 0⟩ (pc j) c b
  rw [h6] at h8
  exact (ZeroImpSubUnitImp.isGLB_abs_exists_ge_zero_eq_sub _ _ _ _ _).unique h8

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def smulStructureStruct (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure Struct7 (r : FintypeImpTagNamespace C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : FintypeImpTagNamespace E E) (ξ : J → E) :
    Prop where
  fintypeImp3 : FintypeImpTagImpTag r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (mapEqGt pr ∘ b) (mapEqGt pc ∘ a) m =
      r'.N (mapEqGt (smulStructureStruct ξ) ∘ b) (mapEqGt (smulStructureStruct ξ) ∘ a) m

variable {r : FintypeImpTagNamespace C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : FintypeImpTagNamespace E E} {ξ : J → E}

def Pred26 (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : ZeroImpSubUnitImp r) (ρ' : ZeroImpSubUnitImp r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  ZeroImpSubUnitImp.Struct58 (ρ.pull (mapEqGt pc) (mapEqGt pr)) (ρ'.pull (mapEqGt (smulStructureStruct ξ)) (mapEqGt (smulStructureStruct ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace Struct7
variable (h : Struct7 r pc pr c₀ r₀ r' ξ)
include h

theorem oneOne_eq2 (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.one_one ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal
    (h.agree (fun _ : Unit => ⟨(j', .mk y' hy'), d⟩) (fun _ : Unit => ⟨(j, .mk y hy), c⟩) 1)).trans
    (h.fintypeImp3.oneOne_eq2 _ _ c d)

theorem unit_eq_gt_zero_bool_eq_gt (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.fn47 (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      integralExpMax ‖y • ξ j‖ β β' := by
  have := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, .mk y hy), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (mapEqGt _), mapEq_eq, smulStructureStruct, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.fintypeImp3.unit_eq_gt_zero_bool_eq_gt _ β β')

theorem bool_eq_gt_sub_unit_eq_gt (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.fn47 (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      integralExpMax ‖y • ξ j‖ β β' := by
  have := h.agree (fun o : Bool => if o then ⟨(j, .mk y hy), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (mapEqGt _), mapEq_eq, smulStructureStruct, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.fintypeImp3.bool_eq_gt_sub_unit_eq_gt _ β β')

variable (j₀ : J) (ρ : ZeroImpSubUnitImp r) (ρ' : ZeroImpSubUnitImp r')

theorem rel_eq_rel12 {j₀ : J} {ρ : ZeroImpSubUnitImp r} {ρ' : ZeroImpSubUnitImp r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : Pred26 pc pr ξ j₀ ρ ρ' A A') (hB : Pred26 pc pr ξ j₀ ρ ρ' B B') : ρ.M.rel A B = ρ'.M.rel A' B' := by
  have := ZeroImpSubUnitImp.Struct58.rel_eq_rel12 (c := 1) (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB
  rw [ENNReal.coe_one, one_mul] at this
  exact this.symm

private theorem pred_mapEq_comp_low {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0)) (b : κ → Tag (J × ℝ≥0)) :
    Pred26 pc pr ξ j₀ ρ ρ' (ρ.high (mapEqGt pc ∘ a) ⊓ ρ.low (mapEqGt pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (mapEqGt (smulStructureStruct ξ) ∘ a) ⊓ ρ'.low (mapEqGt (smulStructureStruct ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  have word := NSFn4.struct_unit_low2 (ρ.pull (mapEqGt pc) (mapEqGt pr)) (ρ'.pull (mapEqGt (smulStructureStruct ξ)) (mapEqGt (smulStructureStruct ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) a b
  rw [low_unit_eq_gt_eq, low_unit_eq_gt_eq] at word
  rw [← h.hr j₀, ← zero_smul ℝ (ξ j₀)]
  exact word

theorem pred_zero5 : Pred26 pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [ZeroImpSubUnitImp.high] using h.pred_mapEq_comp_low j₀ ρ ρ' (Empty.elim : Empty → _) (Empty.elim : Empty → _)

theorem pred_zero_smul_zero2 (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    Pred26 pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [ZeroImpSubUnitImp.high, ZeroImpSubUnitImp.low, mapEq_eq, smulStructureStruct] using
    h.pred_mapEq_comp_low j₀ ρ ρ' (fun _ : Unit => ⟨(j, .mk y hy), c⟩) (Empty.elim : Empty → _)

theorem pred_zero_smul_zero (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    Pred26 pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [ZeroImpSubUnitImp.high, ZeroImpSubUnitImp.low, mapEq_eq, smulStructureStruct, h.hc] using
    h.pred_mapEq_comp_low j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩) fun _ : Unit => ⟨(j, .mk y hy), d⟩

theorem pred_zero12 (j : J) (c b : ℝ) :
    Pred26 pc pr ξ j₀ ρ ρ' (ρ.zero3 ⟨r₀, 0⟩ (pc j) c b) (ρ'.eq7 (ξ j) b ⟨0, c⟩) := by
  have cut := (ρ.pull (mapEqGt pc) (mapEqGt pr)).struct_unit_eq_gt_unit_zero (ρ'.pull (mapEqGt (smulStructureStruct ξ)) (mapEqGt (smulStructureStruct ξ)))
    ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b
  have e : smulStructureStruct ξ j = fn201 0 (ξ j) := funext fun y => (zero_add _).symm
  rwa [pull_mapEq_zero_eq, pull_mapEq_zero_eq, h.hr, e, smulStructureStruct, zero_smul] at cut

theorem pred_sup_zero_sup {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, Pred26 pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    Pred26 pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa only [sup_empty, bot_sup_eq] using h.pred_zero5 j₀ ρ ρ'
  | cons b B _ ih =>
    rw [sup_cons, sup_cons, sup_assoc, sup_assoc]
    exact ZeroImpSubUnitImp.Struct58.sup (hA b) ih

theorem rel_zero_eq_ofReal_exp_mul_gaussianReal (j : J) (c b : ℝ) : ρ.M.rel (ρ.zero3 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussianRealZeroOne2 ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_zeroImp5
  rw [h.rel_eq_rel12 (h.pred_zero12 j ρ ρ' j c b) (h.pred_zero5 j ρ ρ'), h.fintypeImp3.rel_zero_eq_ofReal, h.fintypeImp3.rel_zero_eq_ofReal_gaussianReal_norm,
    ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem rel_zero_eq_ofReal_gaussianReal (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2) (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.zero3 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.zero3 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (gaussianRealZeroOne p q s a b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_zeroImp5
  exact (h.rel_eq_rel12 (ZeroImpSubUnitImp.Struct58.inf (h.pred_zero12 j ρ ρ' j 0 a) (h.pred_zero12 j ρ ρ' j' 0 b)) (h.pred_zero5 j ρ ρ')).trans
    (h.fintypeImp3.rel_zero_eq_ofReal2 ρ' _ _ hp hq hs a b)

theorem rel_sup_eq_gt_zero_add_mul (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.zero3 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨ρ'⟩ := r'.nonempty_zeroImp5
  obtain ⟨B, hB⟩ := h.fintypeImp3.rel_sup_eq_gt_zero_add_zero ρ' (y • ξ j) c hε
  refine ⟨B.image (· / y), (ρ.M.rel_le_rel7 (le_sup_left (b := ρ.K ⟨r₀, 0⟩)) _).trans ?_⟩
  rw [h.rel_eq_rel12 (h.pred_zero_smul_zero2 j ρ ρ' j hy.le c) (h.pred_sup_zero_sup j ρ ρ' _ fun b => h.pred_zero12 j ρ ρ' j (c + y * b) b),
    sup_image]
  refine (NSAntiAntitoneEq.rel_le_rel_add_rel5 _ _ _).trans ?_
  rw [ρ'.M.rel2 le_sup_right, add_zero]
  convert hB using 4
  funext b
  rw [Function.comp_apply, ← NSAntiAntitoneEq.eq_smul_eq_smul_eq ρ' (ξ j) hy, mul_div_cancel₀ b hy.ne']

theorem atTop_eq_gt_sub (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.Eq7 atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.zero3 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.nonempty_zeroImp5
  have imp2 := LatticeSystemRelFintypeSubImp.Eq7.aux214 (h.fintypeImp3.tendsto_eq_gt_rel_zero_smul_sub ρ' (ξ j) c hb)
    (.aux217 (.of_forall fun _ => NSAntiAntitoneEq.zero_le21 ρ' (ξ j) b ⟨0, c⟩))
  refine imp2.congr' ((eventually_ge_atTop 0).mono fun y hy => ?_)
  exact (h.rel_eq_rel12 (h.pred_zero_smul_zero j ρ ρ' j hy c _) (h.pred_zero12 j ρ ρ' j c b)).symm

end Struct7
end CoreLib.Networks.NSPred4
