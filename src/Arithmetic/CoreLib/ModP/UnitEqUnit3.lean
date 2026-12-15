module

public import Arithmetic.CoreLib.FinSystem.OppositeInner
public import Arithmetic.CoreLib.FinSystem.MapEndLeOfExistsSet
import Arithmetic.CoreLib.RFiltration.Lemmas
import Arithmetic.CoreLib.LatticeSystem.BotSubMapEndEq
import Arithmetic.CoreLib.FinSystem.MemIInfOneIff
import Arithmetic.CoreLib.RFiltration.InnerEqSubInner

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFintypeImpZero
open MetricCone FinSystem LatticeSystem LatticeSystem.Sub
variable {K : Type} [Field K] {M N : FinSystem.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def MulEqAnd (a b : M.F) (e : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Prop := e * e = e ∧ ∀ U, RFiltration.Pred37 a b U → U.mapEnd e ≤ U

def Struct45 (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, MulEqAnd a b e → S.mapEnd e ≤ S

theorem struct_bot_sub : Struct45 a b (⊥ : M.Sub ι) := fun e _ => (bot_sub_mapEnd_eq e).le

theorem Struct45.aux20 {S T : M.Sub ι} (hS : Struct45 a b S) (hT : Struct45 a b T) : Struct45 a b (S ⊔ T) := fun e he =>
  (mapEnd_eq_mapEnd e S T).trans_le (sup_le_sup (hS e he) (hT e he))

theorem struct_along (v : ι → K) {U : M.Sub Unit} (hU : RFiltration.Pred37 a b U) : Struct45 a b (U.along v) := fun e he =>
  (map_mapEnd_eq_mapEnd e _ U).trans_le (map_le_map2 _ (he.2 U hU))

theorem mulEq_and_mapEnd_top (h : RFiltration.Opposite a b) (t : ℝ) : ∃ e, MulEqAnd a b e ∧ mapEnd e ⊤ = a.step t := by
  have comm : RFiltration.Struct48 (fun _ : Unit => a) fun _ => b := ⟨fun _ => h, fun _ _ => ⟨h.pred87, h.pred81⟩⟩
  obtain ⟨C, cell, pred5⟩ := comm.aux489
  obtain ⟨e, -, inter, -, image, predPred⟩ := mapEnd_le_of_exists_set C
  have field91 : MeasurableSet {p : Unit → ℝ | t ≤ p ()} := measurableSet_le measurable_const (measurable_pi_apply ())
  refine ⟨e _, ⟨?_, fun U hU => (predPred U).1 (pred5 U fun _ => hU) _ field91⟩, (image _ field91).trans (cell () t).1⟩
  rw [← inter _ _ field91 field91, Set.inter_self]

theorem eqPullback_eq_eqPullback {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (he : e * e = e)
    (image : mapEnd e ⊤ = c') {S T : M.Sub ι} (hS : S.mapEnd e ≤ S) (hT : T.mapEnd e ≤ T) :
    eqPullbackSelMat h ι S ⊓ eqPullbackSelMat h ι T = eqPullbackSelMat h ι (S ⊓ T) := by
  have mem : ∀ {x : ι → M.W}, x ∈ (c'.pow ι).1 ↔ ∀ i, e.1 (x i) = x i := by
    intro x
    simp only [mem_one_iff_eq_gt_mem, ← image, mem_top_sub_mapEnd he, forall_const]
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  have fn51 : eqPullbackSelMat h ι T ≤ eqPullbackSelMat h ι (T ⊓ c.pow ι ⊔ c'.pow ι) :=
    (eqPullback_le_eqPullback_iff h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right))
  refine le_antisymm ((inf_le_inf_left _ fn51).trans ?_) ((eqPullbackSelMat h ι).mono.map_inf_le S T)
  rw [← eqPullback_eq_eqPullback3 h le_sup_right, eqPullback_le_eqPullback_iff]
  rintro x ⟨⟨hxS, x2⟩, hxc⟩
  obtain ⟨t, ⟨ht, -⟩, β, hβ, rfl⟩ := Submodule.mem_sup.1 x2
  have low : (fun i => e.1 ((t + β) i)) ∈ (c'.pow ι).1 := mem.2 fun i => idem _
  have statement_eq : (t + β - fun i => e.1 ((t + β) i)) = t - fun i => e.1 (t i) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, map_add, mem.1 hβ i, add_sub_add_right_eq_sub]
  refine Submodule.mem_sup.2 ⟨_, ⟨⟨sub_mem hxS (mapEnd_le_iff_mem.1 hS _ hxS), ?_⟩,
    sub_mem hxc (pow_le_pow6 h low)⟩, _, low, sub_add_cancel _ _⟩
  rw [statement_eq]
  exact sub_mem ht (mapEnd_le_iff_mem.1 hT _ ht)

theorem dimOf_defFin_eq_dimOf (h : RFiltration.Opposite a b) (C : M.FinAddOne) (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : Struct45 a b S) (hT : Struct45 a b T) : dimOf (C.defFinAddEq ι S ⊓ C.defFinAddEq ι T) = dimOf (S ⊓ T) := by
  have h6 : ∀ j, ∃ e, MulEqAnd a b e ∧ mapEnd e ⊤ = C.c j := fun j => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    · exact ⟨1, ⟨mul_one 1, fun U _ => (mapEnd_one_eq U).le⟩, mapEnd_one_eq ⊤⟩
    · exact ⟨0, ⟨mul_zero 0, fun U _ => (mapEnd_zero_eq_bot U).trans_le bot_le⟩, mapEnd_zero_eq_bot ⊤⟩
    · exact mulEq_and_mapEnd_top h t
  rw [← C.eq54.dimOfEqDimOf ι (S ⊓ T), ← inf_idem (C.eq54.eq53 ι (S ⊓ T))]
  refine (C.dimOf_defFin_eq_dimOf S T).trans (Eq.trans ?_ (C.dimOf_defFin_eq_dimOf _ _).symm)
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e, he, image⟩ := h6 j.succ
  rw [inf_idem, eqPullback_eq_eqPullback _ he.1 image (hS e he) (hT e he)]

theorem eq_of_exists_finSystem (a : M.F) : ∃ (N : FinSystem.{0} K) (d : FintypeSubImp M N) (a' : N.F), OppositeInner_Eq d a a' ∧
    ∀ b, RFiltration.Opposite a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), Struct45 a b S → Struct45 a b T →
      d.eq53 ι (S ⊔ T) = d.eq53 ι S ⊔ d.eq53 ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, eq53, -⟩ := eq_top_or_eq3 M a (SysAction.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', eq53, fun b h ι _ S T hS hT => ?_⟩
  set d := U.eq54 fun i => (C i).eq54
  have meet : dimOf (d.eq53 ι S ⊓ d.eq53 ι T) = dimOf (S ⊓ T) := by
    rw [U.eq_eqEq_eq_gt, U.eq_eqEq_eq_gt, ← U.eq65, U.dimOfEqGt3]
    exact (congrArg _ (funext fun i => dimOf_defFin_eq_dimOf h (C i) (hC i) hS hT)).trans (eq_gt_eq7 _)
  refine (ModularVal.eq179 ((d.eq53 ι).mono.le_map_sup S T) ?_).symm
  have := dimOf_add_dimOf_eq_dimOf_add_dimOf (d.eq53 ι S) (d.eq53 ι T)
  rw [eq_dimOf, eq_dimOf, d.dimOfEqDimOf]
  rw [meet, d.dimOfEqDimOf, d.dimOfEqDimOf] at this
  linarith [dimOf_add_dimOf_eq_dimOf_add_dimOf S T]

theorem dimOf_eq_along_eq {v : ι → K} (fn94 : v ≠ 0) (U : M.Sub Unit) : dimOf (M := M) (U.along v) = dimOf U := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 fn94
  refine dimOf_eq_map_eq_dimOf (pullback_bot_sub_eq2 (s := Matrix.of fun _ k => if k = i then (v i)⁻¹ else 0) ?_) U
  ext
  simp [Matrix.mul_apply, inv_mul_cancel₀ hi]

theorem along_eq_unit_along (d : FintypeSubImp M N) (v : ι → K) (U : M.Sub Unit) : d.eq53 ι (U.along v) = (d.eq53 Unit U).along v := by
  refine (ModularVal.eq179 (L := N.Sub ι) (d.map_le _ U) ?_).symm
  rcases eq_or_ne v 0 with rfl | fn94
  · rw [show (Matrix.of fun i (_ : Unit) => (0 : ι → K) i) = 0 from rfl, map_zero_matrix_eq, map_zero_matrix_eq, d.bot_eq_bot]
  · exact ((d.dimOfEqDimOf ι _).trans ((dimOf_eq_along_eq fn94 U).trans ((d.dimOfEqDimOf Unit U).symm.trans (dimOf_eq_along_eq fn94 _).symm))).le

section Sum
variable {d : FintypeSubImp M N} (sup : ∀ S T : M.Sub ι, Struct45 a b S → Struct45 a b T → d.eq53 ι (S ⊔ T) = d.eq53 ι S ⊔ d.eq53 ι T)
include sup

theorem struct_iSup_along_sub {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit} (hU : ∀ i, RFiltration.Pred37 a b (U i)) :
    Struct45 a b (⨆ i, (U i).along (v i) : M.Sub ι) ∧
      d.eq53 ι (⨆ i, (U i).along (v i)) = ⨆ i, ((d.eq53 Unit (U i)).along (v i) : N.Sub ι) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨struct_bot_sub, d.bot_eq_bot⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact ⟨(struct_along _ (hU i)).aux20 ih.1, by rw [sup _ _ (struct_along _ (hU i)) ih.1, ih.2, along_eq_unit_along]⟩
end Sum

section ImpEq
variable {d : FintypeSubImp M N} {a' : N.F} (eq53 : OppositeInner_Eq d a a') (h : RFiltration.Opposite a b)
include eq53 h

theorem unit_eq8 : d.unit2 b = a' := by
  have opposite2 : RFiltration.Opposite (d.unit2 a) (d.unit2 b) :=
    d.opposite_unit2 h (RFiltration.dist_pushforward_eq_dist _ _ _ ((inner__eq_inner_ _ _).trans ((eq53.inner__eq b).trans (inner__eq_inner_ _ _))))
  exact eq53.opposite2.aux340 (eq53.pred5 b) eq53.opposite2.pred81 (Eq.trans opposite2.symm (Eq.symm eq53.opposite2.symm))

theorem unit_eq_unit18 {y : M.F} (hy : RFiltration.Pred64 a b y) : d.unit2 (y ⊞₂ b) = d.unit2 y ⊞₂ a' := by
  rw [d.unit_eq_unit8, unit_eq8 eq53 h]
  rw [unit_eq8 eq53 h, eq53.opposite2.inner__eq_sub_inner_ (eq53.pred5 y), eq53.inner__eq, h.inner__eq_sub_inner_ hy]
end ImpEq

theorem dimOf_eq_iSup_along_eq_step {a b b' : M.F} (h : RFiltration.Opposite a b) (h' : RFiltration.Opposite a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, RFiltration.Pred64 a b (x i) ∧ RFiltration.Pred64 a b' (x i))
    (hy : ∀ k, RFiltration.Pred64 a b (y k) ∧ RFiltration.Pred64 a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    dimOf (M := M) ((⨆ i, along (v i) ((x i).step (α i))) ⊔ (⨆ k, along (v' k) ((y k ⊞₂ b).step (β k)))) =
    dimOf (M := M) ((⨆ i, along (v i) ((x i).step (α i))) ⊔ (⨆ k, along (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', eq53, sup⟩ := eq_of_exists_finSystem a
  have read : ∀ c, RFiltration.Opposite a c → (∀ i, RFiltration.Pred64 a c (x i)) → (∀ k, RFiltration.Pred64 a c (y k)) →
      dimOf (M := M) ((⨆ i, along (v i) ((x i).step (α i))) ⊔ (⨆ k, along (v' k) ((y k ⊞₂ c).step (β k)))) =
      dimOf (M := N) ((⨆ i, along (v i) ((d.unit2 (x i)).step (α i))) ⊔
        (⨆ k, along (v' k) ((d.unit2 (y k) ⊞₂ a').step (β k)))) := fun c hc x2 x3 => by
    obtain ⟨x4, e₁⟩ := struct_iSup_along_sub (sup c hc ρ) v fun i => x2 i (α i)
    obtain ⟨x5, e₂⟩ := struct_iSup_along_sub (sup c hc ρ) v' fun k => hc.pred83 (x3 k) hc.pred81 (β k)
    rw [← d.dimOfEqDimOf, sup c hc ρ _ _ x4 x5, e₁, e₂]
    simp only [← d.step_eq_step13, unit_eq_unit18 eq53 hc (x3 _)]
  rw [read b h (fun i => (hx i).1) fun k => (hy k).1, read b' h' (fun i => (hx i).2) fun k => (hy k).2]

end CoreLib.ModP.NSFintypeImpZero
