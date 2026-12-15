module

public import Arithmetic.CoreLib.NSActOnOne.CarrierEqTheoremSubEqPow

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSActOnOne
universe u
open LatticeSystem LatticeSystem.Sub
variable {R : Type} [CommRing R]

theorem fintypeSub_tov747052_eq_gt_mul_rel (M : LatticeSystemRelFintypeSubImp.{u} R) (c : ℝ≥0) : FintypeSubLe M.toLatticeSystem fun A B => c * M.rel A B where
  rel2 h := by rw [M.rel2 h, mul_zero]
  fintypeSubRelEqRel A B := by rw [M.fintypeSubRelEqRel]
  rel_add h h' := by rw [M.rel_add h h', mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem iSup_ne2 {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞} (h : (⨆ n, c * f n) ≠ ∞) :
    (⨆ n, f n) ≠ ∞ := fun e => h (by rw [← ENNReal.mul_iSup, e, ENNReal.mul_top (by simpa using hc)])

private theorem tendsto_eq_gt_mul3 (c : ℝ≥0) {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c * f n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := c)))

theorem strictFintype_ofData_tov747052_eq_gt_mul_rel (M : FinSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    StrictFintypeSub (LatticeSystemRelFintypeSubImp.ofData M.toLatticeSystem (fun A B => c * M.rel A B) h) where
  strict e := M.strict ((mul_eq_zero.1 e).resolve_left (by simpa using hc))
  complete :=
    { up A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.up A hA (iSup_ne2 hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_eq_gt_mul3 c lim⟩
      down A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.down A hA (iSup_ne2 hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_eq_gt_mul3 c lim⟩ }
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section ImpImp2
variable {κ : Type} [Fintype κ]

theorem fintypeSub_eq_gt_rel_carrierEq (M : LatticeSystemRelFintypeSubImp.{u} R) (A B : M.toLatticeSystem.Sub κ) (hBA : B ≤ A) :
    FintypeSubLe (LatticeSystem.fn148 A B hBA) fun S T => M.rel (carrierEqOneDef S) (carrierEqOneDef T) where
  rel2 h := M.rel2 (carrierEq_le_carrierEq_iff3.2 h)
  fintypeSubRelEqRel S T := by rw [carrierEq_eq_carrierEq3, M.fintypeSubRelEqRel]
  rel_add h h' := M.rel_add (carrierEq_le_carrierEq_iff3.2 h) (carrierEq_le_carrierEq_iff3.2 h')
  rel_map t S T := by
    rw [carrierEq_eq_carrierEq4, carrierEq_map_eq_carrierEq, carrierEq_pullback_eq_carrierEq, sup_assoc, sup_eq_right.2 (eqGt_le_carrierEq T), M.rel_map]
    refine M.rel_eq_rel9 ?_
    rw [inf_comm (Sub.pullback _ _), ← inf_assoc, inf_eq_left.2 (carrierEq_le_eqGt S)]

theorem strictFintype_ofData_eq_gt_rel_carrierEq (M : LatticeSystemStrictFintypeSubRel.{u} R) (A B : M.toLatticeSystem.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    StrictFintypeSub (LatticeSystemRelFintypeSubImp.ofData (LatticeSystem.fn148 A B hBA) (fun S T => M.rel (carrierEqOneDef S) (carrierEqOneDef T)) h') where
  strict e := carrierEq_le_carrierEq_iff3.1 (M.strict e)
  complete :=
    { up S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.up (fun n => carrierEqOneDef (S n)) (fun _ _ l => carrierEq_le_carrierEq_iff3.2 (hS l)) hb
        have low : B.eqGt15 _ ≤ X := (eqGt_le_carrierEq (S 0)).trans (M.strict (h₀ 0))
        have high : X ≤ A.eqGt15 _ := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_le_rel3 X (carrierEq_le_eqGt (S n))
        refine ⟨theoremSubCarrierEq hBA X, ?_⟩
        change (∀ n, M.rel _ (carrierEqOneDef _) = 0) ∧ Tendsto (fun n => M.rel (carrierEqOneDef _) _) _ _
        rw [carrierEq_theoremSub_eq low high]
        exact ⟨h₀, lim⟩
      down S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.down (fun n => carrierEqOneDef (S n)) (fun _ _ l => carrierEq_le_carrierEq_iff3.2 (hS l)) hb
        have high : X ≤ A.eqGt15 _ := (M.strict (h₀ 0)).trans (carrierEq_le_eqGt (S 0))
        have low : B.eqGt15 _ ≤ X := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_le_rel7 (eqGt_le_carrierEq (S n)) X
        refine ⟨theoremSubCarrierEq hBA X, ?_⟩
        change (∀ n, M.rel (carrierEqOneDef _) _ = 0) ∧ Tendsto (fun n => M.rel _ (carrierEqOneDef _)) _ _
        rw [carrierEq_theoremSub_eq low high]
        exact ⟨h₀, lim⟩ }
  fin := by
    change M.rel (carrierEqOneDef _) (carrierEqOneDef _) ≠ ∞
    rw [carrierEq_top_sub_eq, carrierEq_bot_sub_eq, M.rel_eqGt_eq_card_mul_rel]
    simpa using h
end ImpImp2

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → LatticeSystem.{u} R}
def iInf3 (N : J → LatticeSystem.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (LatticeSystem.piProd N).Sub ι where
  toFun := iInfOneComap
  invFun := omitFintypeTheorem
  left_inv := omitFintype_iInf_eq
  right_inv := iInf_omitFintype_eq
  map_rel_iff' := iInf_le_iInf_iff
theorem omitFintype_le_omitFintype {A B : (LatticeSystem.piProd N).Sub ι} (h : A ≤ B) (j : J) : omitFintypeTheorem A j ≤ omitFintypeTheorem B j :=
  (iInf3 N ι).symm.monotone h j
theorem omitFintype_eq_omitFintype2 (A B : (LatticeSystem.piProd N).Sub ι) (j : J) : omitFintypeTheorem (A ⊓ B) j = omitFintypeTheorem A j ⊓ omitFintypeTheorem B j :=
  congrFun ((iInf3 N ι).symm.map_inf A B) j
theorem omitFintype_eq_omitFintype (A B : (LatticeSystem.piProd N).Sub ι) (j : J) : omitFintypeTheorem (A ⊔ B) j = omitFintypeTheorem A j ⊔ omitFintypeTheorem B j :=
  congrFun ((iInf3 N ι).symm.map_sup A B) j
theorem omitFintype_map_eq_omitFintype (t : Matrix κ ι R) (A : (LatticeSystem.piProd N).Sub ι) (j : J) : omitFintypeTheorem (A.map t) j = (omitFintypeTheorem A j).map t := by
  conv_lhs => rw [← iInf_omitFintype_eq A, ← iInf_eq_gt_map, omitFintype_iInf_eq]
theorem omitFintype_pullback_eq_omitFintype (t : Matrix κ ι R) (A : (LatticeSystem.piProd N).Sub κ) (j : J) :
    omitFintypeTheorem (A.pullback t) j = (omitFintypeTheorem A j).pullback t := by
  conv_lhs => rw [← iInf_omitFintype_eq A, ← iInf_eq_gt_pullback, omitFintype_iInf_eq]
end Comp

variable [Fintype J]
theorem fintypeSub_piProd_eq_gt_tov747052_eq_gt (M : J → FinSystem.{u} R) : FintypeSubLe (LatticeSystem.piProd fun j => (M j).toLatticeSystem)
    fun A B => ∑ j, (M j).rel (omitFintypeTheorem A j) (omitFintypeTheorem B j) where
  rel2 h := Finset.sum_eq_zero fun j _ => (M j).rel2 (omitFintype_le_omitFintype h j)
  fintypeSubRelEqRel A B := by simp only [omitFintype_eq_omitFintype2, LatticeSystemRelFintypeSubImp.fintypeSubRelEqRel]
  rel_add h h' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (M j).rel_add (omitFintype_le_omitFintype h j) (omitFintype_le_omitFintype h' j)
  rel_map t A B := by simp only [omitFintype_eq_omitFintype, omitFintype_map_eq_omitFintype, omitFintype_pullback_eq_omitFintype, LatticeSystemRelFintypeSubImp.rel_map]

private theorem iSup_ne {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) : (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h (iSup_mono fun _ => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem tendsto_eq_gt_sum_atTop_zero {f : ℕ → J → ℝ≥0∞} (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, f n j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun j _ => h j

theorem strictFintype_ofData_piProd_eq_gt_tov747052_eq (M : J → FinSystem.{u} R) (h) : StrictFintypeSub (LatticeSystemRelFintypeSubImp.ofData (LatticeSystem.piProd fun j => (M j).toLatticeSystem)
    (fun A B => ∑ j, (M j).rel (omitFintypeTheorem A j) (omitFintypeTheorem B j)) h) where
  strict {_ _ A B} e := (iInf3 _ _).symm.le_iff_le.1 fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.1 e j (Finset.mem_univ j))
  complete :=
    { up A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.up (fun n => omitFintypeTheorem (A n) j)
          (fun _ _ l => omitFintype_le_omitFintype (hA l) j) (iSup_ne hb j)
        refine ⟨iInfOneComap B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [omitFintype_iInf_eq, h₀]
        · exact tendsto_eq_gt_sum_atTop_zero fun j => by simpa only [omitFintype_iInf_eq] using lim j
      down A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.down (fun n => omitFintypeTheorem (A n) j)
          (fun _ _ l => omitFintype_le_omitFintype (hA l) j) (iSup_ne hb j)
        refine ⟨iInfOneComap B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [omitFintype_iInf_eq, h₀]
        · exact tendsto_eq_gt_sum_atTop_zero fun j => by simpa only [omitFintype_iInf_eq] using lim j }
  fin := ENNReal.sum_ne_top.2 fun j _ => FinSystem.rel_ne6 _ _

end Pi

end CoreLib.NSActOnOne
