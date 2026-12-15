module

public import Arithmetic.CoreLib.JetTheory.DimOfAddMulBasisVec
public import Arithmetic.CoreLib.JetTheory.ActOnTheoremStruct
public import Arithmetic.CoreLib.JetTheory.NonemptyWittVectorEqAdd
import Arithmetic.CoreLib.JetTheory.EqGtPrOfMul
import Arithmetic.CoreLib.JetTheory.EqMapProdEqGt

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem
open MetricCone CoreLib.ModP
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → Omega → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem insert_eq_single_one {β : σ} {T : Finset σ} (h : β ∉ T) : fn126 (insert β T) = Pi.single β 1 + fn126 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [fn126, e, h]
  · simp [fn126, e]

namespace StructLtIsUniform
variable (d : StructLtIsUniform ζ κ j E)

private theorem absFalse_insert_zero_eq (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    absFalseEqOneTheorem ζ j E z (fn126 (insert β T)) 0 = (d.auxMapDimOf β (z β)).up ⊞₂ absFalseEqOneTheorem ζ j E z (fn126 T) 0 := by
  rw [← d.absFalse_single_one_zero, ← d.absFalse_add_eq_absFalse, insert_eq_single_one h, add_zero]

include d in
private theorem absFalse_zero_eq_absFalse {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    absFalseEqOneTheorem ζ j E z (fn126 T) 0 = absFalseEqOneTheorem ζ j E z' (fn126 T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.dependsOnRV z fun _ => le_rfl).trans (d.dependsOnRV z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [d.absFalse_insert_zero_eq z hβ, d.absFalse_insert_zero_eq z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem fn79 (β β' : σ) (h : β ≠ β') (w w') :
    (d.auxMapDimOf β w).Pred64 (d.auxMapDimOf β' w').up ∧ (d.auxMapDimOf β w).Pred64 (d.auxMapDimOf β' w').field98 := d.auxMap_pred_auxMap_and h w w'

variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, WittVectorImpLabelledNetwork (d.auxMapDimOf β) D c)

private def eqMapEqGt (ξ : JetTheory.Jet.WittPt p σ (Fpbar p)) : (LabelledNetwork W.M)ˣ :=
  eqMapProdEq d.fn79 (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem eqMap_one_eq_mapProd (ξ : JetTheory.Jet.WittPt p σ (Fpbar p)) : (eqMapEqGt u ξ).1 = mapProdTheorem fun β => ((u β).U (ξ β)).1 := rfl
private theorem eqMap_inv_one_eq (ξ : JetTheory.Jet.WittPt p σ (Fpbar p)) : (eqMapEqGt u ξ)⁻¹.1 = mapProdTheorem fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem eqMap_zero_eq_one : eqMapEqGt u 0 = 1 := Units.ext (by simp only [eqMap_one_eq_mapProd, Pi.zero_apply, WittVectorImpLabelledNetwork.U_zero]; exact mapProd_eq_gt_one)

private theorem impExists_eq_gt_mapProd {f : σ → WittVector p (Fpbar p) → LabelledNetwork W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → LabelledNetwork W.M}
    (hf : ∀ β ξ, Over (d.auxMapDimOf β) (f β ξ)) (eq53 : ∀ β, Pred3 (d.auxMapDimOf β 0) D (f β) (co β)) :
    d.geodPt.ImpExistsMon D fun ξ => mapProdTheorem fun β => f β (ξ β) := fun k k' => by
  have cell := d.geodPt.eq_mapProd_eq_gt d.aux321.cellAbsLeOneEq d.aux321.cellAbsLeSubOne D
  have pr : ∀ (k : σ → ℤ) β, Over (d.auxMapDimOf β) ((d.auxMapDimOf β 0).prOf p D (k β)) := fun _ _ => .aux43 0 _
  obtain ⟨x, wt, val⟩ := eq_gt_map_eq_gt_prod_mem (fun β => (eq53 β).eq_gt_prOf_mul (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, mapProd_mul_mapProd_eq d.fn79 (pr k') fun β => hf β _,
      mapProd_mul_mapProd_eq d.fn79 (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem stab_eqMap_one {S : W.M.Sub Unit} (h : ∀ β w, (d.auxMapDimOf β w).Pred37 S) (ξ : JetTheory.Jet.WittPt p σ (Fpbar p)) :
    Stab (eqMapEqGt u ξ).1 S := stab_map_prod (fun β => (u β).stab_one2 _ (h β)) _

private theorem commute_eqMap_one_add (ξ : JetTheory.Jet.WittPt p σ (Fpbar p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (eqMapEqGt u ξ).1 (d.geodPt.e (add2 ⁻¹' F)) :=
  d.geodPt.commute7 (measurable_add_def_imp hF) (stab_eqMap_one u (fun β w => d.auxMap_pred_cell_add β w hF) ξ)
    (stab_eqMap_one u (fun β w => d.auxMap_pred_cell_add β w hF.compl) ξ)

private theorem cell_abs_le_mapEnd (ξ : JetTheory.Jet.WittPt p σ (Fpbar p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).mapEnd (eqMapEqGt u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.aux321.cellAbsLeEqMapDim, ← d.absFalse_zero_single_one 0]
  exact eq282 (stab_eqMap_one u (fun β' w => d.pred58 β' w 0 rfl a) ξ) (dimOf_eq_mapEnd_one _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem struct_eqMap_inv_mul (ξ ε : JetTheory.Jet.WittPt p σ (Fpbar p)) (β : σ) :
    Struct55 ((eqMapEqGt u ε)⁻¹ * (eqMapEqGt u ξ)⁻¹ * eqMapEqGt u (ξ + ε)).1 (d.auxMapDimOf β 0).up (d.auxMapDimOf β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : JetTheory.Jet.WittPt p σ (Fpbar p)) β, Over (d.auxMapDimOf β) ((u β).U (ξ β))⁻¹.1 := fun ξ β => ((u β).over _).inv2
  rw [Units.val_mul, Units.val_mul, eqMap_inv_one_eq, eqMap_inv_one_eq, eqMap_one_eq_mapProd, mapProd_mul_mapProd_eq d.fn79 (inv ε) (inv ξ),
    mapProd_mul_mapProd_eq d.fn79 (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine struct_map_prod_length (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (eqMap_smul_iff_struct.1 ((u β').field29 (ξ β') (ε β'))).1
  · have aux25 := fun a w => (d.auxMap_pred_auxMap_and h w 0).1 a
    refine (Struct55.struct_zero fun a => ?_).mono (by positivity)
    exact (((u β').inv_one2 _ (aux25 a)).mul ((u β').inv_one2 _ (aux25 a))).mul ((u β').stab_one2 _ (aux25 a))

private theorem struct_one_absFalse_zero {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : Struct55 ((u β).U (z' β)).1 (absFalseEqOneTheorem ζ j E z (fn126 T) 0) (absFalseEqOneTheorem ζ j E z' (fn126 T) 0) (c / (p : ℝ) ^ D) := by
  have Pred41 : ∀ T : Finset σ, β ∉ T → Struct55 ((u β).U (z' β)).1 (absFalseEqOneTheorem ζ j E z (fn126 T) 0) (absFalseEqOneTheorem ζ j E z' (fn126 T) 0) 0 :=
    fun T hT => by
    rw [d.absFalse_zero_eq_absFalse (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .struct_zero fun a => (u β).stab_one2 _ fun w => d.pred58 β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, d.absFalse_insert_zero_eq z (T.notMem_erase β), d.absFalse_insert_zero_eq z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (eqMap_smul_iff_struct.1 ((u β).pt (z' β))).1.box (Pred41 _ (T.notMem_erase β))
  · exact (Pred41 T hβ).mono (by positivity)

private theorem struct_map_eq_gt_one_prod_absFalse (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    Struct55 (l.map fun β => ((u β).U (z β)).1).prod (absFalseEqOneTheorem ζ j E 0 (fn126 T) 0)
      (absFalseEqOneTheorem ζ j E (fun β => if β ∈ l then z β else 0) (fn126 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using Struct55.struct_zero fun a => Stab.one_one ((absFalseEqOneTheorem ζ j E 0 (fn126 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := struct_one_absFalse_zero u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem struct_eqMap_intPt_fpbar (z : σ → ℤ) (T : Finset σ) : Struct55 (eqMapEqGt u (JetTheory.Jet.intPt p (Fpbar p) z)).1 (absFalseEqOneTheorem ζ j E 0 (fn126 T) 0)
    (absFalseEqOneTheorem ζ j E z (fn126 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := struct_map_eq_gt_one_prod_absFalse u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end StructLtIsUniform

theorem StructLtIsUniform.nonempty_wittPt_geodPt (d : StructLtIsUniform ζ κ j E) (hp : p ≠ 2) : ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (WittPtFpbarImp d.geodPt D c) := by
  choose c hc using fun β => nonempty_wittVector_eq_add hp (d.b.X β) (d.b.dimOf β)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨Fintype.card σ * ⌈C⌉₊, (eventually_all.2 hc).mono fun D hD => ?_⟩
  let u : ∀ β, WittVectorImpLabelledNetwork (d.auxMapDimOf β) D ⌈C⌉₊ := fun β => (hD β).some.mono ((hC ⟨β, rfl⟩).trans (Nat.le_ceil C))
  have const : ((Fintype.card σ * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * (⌈C⌉₊ / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := eqMapEqGt u
            zero := eqMap_zero_eq_one u
            poly := impExists_eq_gt_mapProd (fun β => (u β).over) fun β => (u β).field17
            impExistsEqGt := impExists_eq_gt_mapProd (fun β ξ => ((u β).over ξ).inv2) fun β => (u β).predZeroEq
            setImpMeasurableSetImpCommute := fun ξ _ => commute_eqMap_one_add u ξ
            cellAbsLe := cell_abs_le_mapEnd u
            field29 := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ struct_eqMap_intPt_fpbar u (Nat.cast_nonneg _) z T a }⟩
  rw [const]
  exact (congrArg _ (d.aux321.cellAbsLeOneEq β a)).trans_le
    ((struct_eqMap_inv_mul u (Nat.cast_nonneg _) ξ ε β a).trans_eq (d.aux321.cellAbsLeOneEq β _).symm)

end CoreLib.JetTheory.TransferProp
