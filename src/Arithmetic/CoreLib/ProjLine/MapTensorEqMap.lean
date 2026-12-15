module

public import Arithmetic.CoreLib.ISupAlongEq
import Arithmetic.CoreLib.FinSystem.MemIInfOneIff
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSFintypeSubStruct
open LatticeSystem.Sub FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem mem_one_iff_eq_gt_mem_one2 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.fn169 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_piProd_one_iff_eq_gt (mem_pullback_one_iff_actOn_mem_one.trans (mem_piProd_one_iff_eq_gt.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (actOn_eq_gt Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

theorem le243 {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.fn169 T ≤ S'.fn169 T' :=
  fun _ hx => mem_one_iff_eq_gt_mem_one2.2 ⟨fun k => h ((mem_one_iff_eq_gt_mem_one2.1 hx).1 k), fun i => h' ((mem_one_iff_eq_gt_mem_one2.1 hx).2 i)⟩

theorem eq447 (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').fn169 T = S.fn169 T ⊓ S'.fn169 T := eq213 fun x => by
  simp only [mem_one_iff_eq_gt_mem_one2, mem_one_iff_mem_one_and_mem, forall_and]
  tauto

theorem bot_sub_eq_bot3 (T : M.Sub κ) : (⊥ : M.Sub ι).fn169 T = ⊥ := bot_unique fun _ hx =>
  mem_bot_sub_one_iff_eq_zero.2 (funext fun p => congrFun (mem_bot_sub_one_iff_eq_zero.1 ((mem_one_iff_eq_gt_mem_one2.1 hx).1 p.2)) p.1)

theorem eq_pullback_selMat_prodComm (S : M.Sub ι) (T : M.Sub κ) : T.fn169 S = (S.fn169 T).pullback (selMat K (Equiv.prodComm ι κ)) :=
  eq213 fun x => by
    rw [mem_pullback_selMat_one, mem_one_iff_eq_gt_mem_one2, mem_one_iff_eq_gt_mem_one2]
    exact and_comm

theorem le_pullback_selMat_prodComm {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.fn169 S ≤ B.pullback (selMat K (Equiv.prodComm ι κ)) ↔ S.fn169 T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (eq_pullback_selMat_prodComm S T).trans_le (aux293 _ h)⟩
  exact mem_pullback_selMat_one (x := fun p => x p.swap).1 (h (mem_one_iff_eq_gt_mem_one2.2 (mem_one_iff_eq_gt_mem_one2.1 hx).symm))

omit [Fintype ι'] [Fintype κ'] in
theorem eq_gt_actOn_tensor (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => actOn M.W (t ⊗ₖ t') x (i', k')) = actOn M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [actOn_eq_sum_smul, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem eq_gt_actOn_tensor_eq_actOn_sum (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => actOn M.W (t ⊗ₖ t') x (i', k')) = actOn M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [actOn_eq_sum_smul, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]

theorem map_le_map4 (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.fn169 T).map (t ⊗ₖ t') ≤ (S.map t).fn169 (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := mem_one_iff_eq_gt_mem_one2.1 hx
  refine mem_one_iff_eq_gt_mem_one2.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · exact ⟨_, S.1.sum_mem fun k _ => S.1.smul_mem _ (col k), (eq_gt_actOn_tensor t t' x k').symm⟩
  · exact ⟨_, T.1.sum_mem fun i _ => T.1.smul_mem _ (row i), (eq_gt_actOn_tensor_eq_actOn_sum t t' x i').symm⟩

theorem pullback_le_pullback_tensor (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.pullback t).fn169 (T.pullback t') ≤ (S.fn169 T).pullback (t ⊗ₖ t') :=
  map_le_iff_le_pullback.1 ((map_le_map4 _ _ t t').trans (le243 (map_le_iff_le_pullback.2 le_rfl) (map_le_iff_le_pullback.2 le_rfl)))

theorem pullback_bot_eq_pullback_bot [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.fn169 T ⊓ pullback (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ pullback t ⊥).fn169 T := by
  have col : ∀ (x : ι × κ → M.W) k, (fun i' => actOn M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k)) =
      actOn M.W t fun i => x (i, k) := fun x k => by
    simp [eq_gt_actOn_tensor, Matrix.one_apply]
  refine eq213 fun x => ?_
  simp only [mem_one_iff_mem_one_and_mem, mem_one_iff_eq_gt_mem_one2, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, forall_and, ← col, funext_iff, Prod.forall, Pi.zero_apply]
  tauto

def FintypeSubStruct (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), LatticeSystem.Struct70 𝒰 ι S → LatticeSystem.Struct70 𝒰' κ T →
    dimOf (M := M) (S.fn169 T) = dimOf S * dimOf T

namespace FintypeSubStruct
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : FintypeSubStruct 𝒰 𝒰')
include h

theorem symm : FintypeSubStruct 𝒰' 𝒰 := fun _ _ _ _ T S hT hS => by
  rw [eq_pullback_selMat_prodComm, dimOf_eq_pullback_eq_dimOf, h S T hS hT, mul_comm]

theorem map_tensor_one_matrix [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : LatticeSystem.Struct70 𝒰 ι S) (hT : LatticeSystem.Struct70 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.fn169 T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).fn169 T := by
  refine eq282 ((map_le_map4 S T t 1).trans_eq (by rw [LatticeSystem.Sub.map_one_matrix_eq])) (le_of_eq ?_)
  have mulAddTheoremComm := dimOf_eq_dimOf_map (t ⊗ₖ (1 : Matrix κ κ K)) (S.fn169 T)
  rw [pullback_bot_eq_pullback_bot, h _ _ hS hT, h _ _ (hS.inf ((LatticeSystem.Struct70.bot _).comap t)) hT, dimOf_eq_dimOf_map t S] at mulAddTheoremComm
  rw [h _ _ (hS.map t) hT]
  linarith

theorem map_one_matrix_tensor [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : LatticeSystem.Struct70 𝒰 ι S) (hT : LatticeSystem.Struct70 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.fn169 T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.fn169 (T.map t) := by
  refine le_antisymm ((map_le_map4 S T 1 t).trans_eq (by rw [LatticeSystem.Sub.map_one_matrix_eq])) fun y hy => ?_
  obtain ⟨x, hx, e⟩ := (h.symm.map_tensor_one_matrix hT hS t).ge
    (mem_one_iff_eq_gt_mem_one2 (x := fun p => y p.swap).2 (mem_one_iff_eq_gt_mem_one2.1 hy).symm)
  refine ⟨fun p => x p.swap, mem_one_iff_eq_gt_mem_one2.2 (mem_one_iff_eq_gt_mem_one2.1 hx).symm, funext fun p => ?_⟩
  refine Eq.trans ?_ (congrFun e p.swap)
  exact Fintype.sum_equiv (Equiv.prodComm ι κ) _ _ fun q => congrArg (· • _) (mul_comm _ _)

theorem map_tensor_eq_map {S : M.Sub ι} {T : M.Sub κ} (hS : LatticeSystem.Struct70 𝒰 ι S) (hT : LatticeSystem.Struct70 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.fn169 T).map (t ⊗ₖ t') = (S.map t).fn169 (T.map t') := by
  classical
  rw [← h.map_one_matrix_tensor (hS.map t) hT, ← h.map_tensor_one_matrix hS hT, map_eq_map_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem eq490 {S S' : M.Sub ι} {T : M.Sub κ} (hS : LatticeSystem.Struct70 𝒰 ι S) (hS' : LatticeSystem.Struct70 𝒰 ι S')
    (hT : LatticeSystem.Struct70 𝒰' κ T) : (S ⊔ S').fn169 T = S.fn169 T ⊔ S'.fn169 T := by
  refine (eq282 (sup_le (le243 le_sup_left le_rfl) (le243 le_sup_right le_rfl))
    (le_of_eq ?_)).symm
  have Sec159 := dimOf_add_dimOf_eq_dimOf_add_dimOf (M := M) (S.fn169 T) (S'.fn169 T)
  rw [← eq447, h _ _ hS hT, h _ _ hS' hT, h _ _ (hS.inf hS') hT] at Sec159
  rw [h _ _ (hS.sup hS') hT]
  linear_combination dimOf T * dimOf_add_dimOf_eq_dimOf_add_dimOf S S' - Sec159

theorem iSup_sub_le_iSup {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, LatticeSystem.Struct70 𝒰 ι (S j))
    (hT : LatticeSystem.Struct70 𝒰' κ T) : LatticeSystem.Sub.fn169 (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).fn169 T : M.Sub (ι × κ)) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => exact (bot_sub_eq_bot3 T).le
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.eq490 (hS j) (LatticeSystem.Struct70.sup2 s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem iSup_sub_iSup_sub {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, LatticeSystem.Struct70 𝒰 ι (S j)) (hT : ∀ j, LatticeSystem.Struct70 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).fn169 (T j') ≤ B) : LatticeSystem.Sub.fn169 (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have word : LatticeSystem.Struct70 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ LatticeSystem.Struct70.sup2 _ fun j _ => hT j
  refine (h.iSup_sub_le_iSup hS word).trans (iSup_le (α := M.Sub _) fun j => ?_)
  exact le_pullback_selMat_prodComm.1 ((h.symm.iSup_sub_le_iSup hT (hS j)).trans
    (iSup_le (α := M.Sub _) fun j' => le_pullback_selMat_prodComm.2 (hB j j')))
end FintypeSubStruct

end NSFintypeSubStruct
end ProjLine
end CoreLib
