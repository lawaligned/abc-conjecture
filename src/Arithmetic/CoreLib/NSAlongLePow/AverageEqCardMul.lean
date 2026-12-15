module

public import Arithmetic.CoreLib.EqOfDataAverage

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.NSAlongLePow
open MetricCone NSAlongEqGt2 LatticeSystem.Sub FinSystem
universe u

variable {K : Type} [Field K] {M M' : FinSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem along_le_pow_along (w : ρ → K) (Z U : M.Sub Unit) : along w (Z ⊓ U) ≤ Z.pow ρ ⊓ along w U := by
  refine le_inf ?_ (along_along w inf_le_right)
  have h := pow_map_le_pow (Matrix.of fun j (_ : Unit) => w j) Z
  rw [pow_unit_eq2] at h
  exact (along_along w inf_le_left).trans h

theorem average_eq_card_mul (z : M.F) : (eq61 ρ z).average = Fintype.card ρ * z.average := by
  rw [RFiltration.average_eq_integral_step, RFiltration.average_eq_integral_step, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [step_eq_step_pow, eq_dimOf, dimOf_eq_pow_eq_card_mul_dimOf, FinSystem.totalOf_sub_eq_card, Fintype.card_unit, Nat.cast_one, one_mul]
  split_ifs <;> ring

theorem ofData_eq_gt_step [DecidableEq ρ] (fn94 : ExistsEqOne v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (ofDataEqGtISupEq fn94 (fun i => z ⊞₂ y i) β).step b ≤ (eq61 ρ z ⊞₂ ofDataEqGtISupEq fn94 y β).step b := by
  rw [RFiltration.step_eq_step7]
  refine le_iInf₂ fun c hc => (ofData_step_le_iff fn94).2 fun i => ?_
  have split : (z ⊞₂ y i).step (b - β i) ≤ ⨆ a, z.step a ⊓ (y i).step (c - β i - a) := by
    rw [RFiltration.step_eq_step7]
    exact iInf₂_le (c - β i) (sub_lt_sub_right (Set.mem_Iio.1 hc) (β i))
  refine (along_along _ split).trans ((FinSystem.map_iSup_sub_eq_iSup_map_sub _ _).trans_le (iSup_mono fun a => ?_))
  refine (along_le_pow_along _ _ _).trans (inf_le_inf_left _ ?_)
  rw [sub_right_comm]
  exact (ofData_step_le_iff fn94).1 le_rfl i

omit [Fintype κ] in
theorem iSup_eq_gt_unit (d : FintypeSubImp M M') (U : κ → M.Sub Unit) :
    iSupAlongEq v (fun i => d.eq53 Unit (U i)) ≤ d.eq53 ρ (iSupAlongEq v U) :=
  iSup_le4 fun i => (d.map_le _ (U i)).trans ((d.eq53 ρ).mono (along_eq_gt_le_iSup v U i))

omit [Fintype κ] in
theorem dimOf_iSup_eq_gt2 (d : FintypeSubImp M M') (U : κ → M.Sub Unit) :
    dimOf (iSupAlongEq v fun i => d.eq53 Unit (U i)) ≤ dimOf (iSupAlongEq v U) :=
  (dimOf_le_dimOf2 (iSup_eq_gt_unit d U)).trans_eq (d.dimOfEqDimOf ρ _)

theorem defFin_map_le_defFin {ι : Type} [Fintype ι] (C : M.FinAddOne) {t : Matrix ρ ι K}
    (field49 : ∀ N : FinSystem.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.defFinAddEq ρ (S.map t) ≤ (C.defFinAddEq ι S).map t := by
  obtain ⟨φ, -, hφ⟩ := C.fintypeSub_and_fintype_sub_app_iInf_eq
  rw [← hφ, ← hφ]
  refine (φ.mono ((LatticeSystem.iInf_le_iInf_iff.2 fun j => ?_).trans_eq (LatticeSystem.iInf_eq_gt_map t _))).trans_eq (φ.fintypeMatrix2 t _)
  rcases h j.castSucc with hj | hj
  · have top : eqPullbackSelMat (C.aux504 j) ι S = ⊤ := by
      rw [← top_le_iff, ← eqPullback_top_eq_top (C.aux504 j) ι, eqPullback_le_eqPullback_iff, top_inf_eq]
      exact le_sup_of_le_left (le_inf hj le_rfl)
    exact le_top.trans_eq ((field49 _).symm.trans (by rw [top]))
  · exact (eqPullback_map_eq_eqPullback _ t hj).le

theorem dimOf_iSup_eq_gt_defFin_unit_eq [DecidableEq ρ] (fn94 : ExistsEqOne v) (C : M.FinAddOne) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    dimOf (iSupAlongEq v fun i => C.defFinAddEq Unit (U i)) = dimOf (iSupAlongEq v U) := by
  refine le_antisymm (dimOf_iSup_eq_gt2 C.eq54 U) ((C.eq54.dimOfEqDimOf ρ _).ge.trans (dimOf_le_dimOf2 ?_))
  have image : ∀ {N : FinSystem.{u} K} (V : κ → N.Sub Unit),
      iSupAlongEq v V = (LatticeSystem.Sub.piProd V).map (Matrix.of fun j (p : Unit × κ) => (v j p.2 : K)) :=
    fun V => iSup_along_eq_gt_eq_piProd (castMat K v) V
  have pow : ∀ c : M.Sub Unit, c.pow (Unit × κ) = LatticeSystem.Sub.piProd fun _ => c := fun c =>
    LatticeSystem.Sub.ext fun x => by
      rw [mem_one_iff_eq_gt_mem, mem_piProd_one_iff_eq_gt]
      exact ⟨fun hx i => hx ((), i), fun hx p => hx p.2⟩
  rw [image, image]
  refine (defFin_map_le_defFin C (fun N => ?_) fun j => ?_).trans_eq (congrArg _ (C.eq54.piProd_eq_piProd_eq_gt U))
  · rw [← piProd_eq_gt_top, ← image]
    exact iSup_eq_top_eq fn94
  · rw [pow]
    exact (h j).imp piProd_le_piProd piProd_le_piProd

theorem dimOf_iSup_sub_dimOf_iSup_eq_gt [DecidableEq ρ] (fn94 : ExistsEqOne v) (C : M.FinAddOne) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    dimOf (iSupAlongEq v U) - dimOf (iSupAlongEq v fun i => C.defFinAddEq Unit (U i)) ≤ Fintype.card κ * (dimOf A - dimOf B) := by
  have up : dimOf (iSupAlongEq v U) - dimOf (iSupAlongEq v fun _ => B) ≤ Fintype.card κ * (dimOf A - dimOf B) := by
    refine (dimOf_iSup_sub_dimOf v U _ hB).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => sub_le_sub_right (dimOf_le_dimOf2 (hA i)) _
  have keep := dimOf_iSup_eq_gt_defFin_unit_eq fn94 C (U := fun _ => B) fun j => (h j).imp (fun l _ => l) fun l _ => l
  have low : dimOf (iSupAlongEq v fun _ => C.defFinAddEq Unit B) ≤ dimOf (iSupAlongEq v fun i => C.defFinAddEq Unit (U i)) :=
    dimOf_le_dimOf2 (monotone_iSup_eq v fun i => (C.defFinAddEq Unit).mono (hB i))
  linarith

end CoreLib.NSAlongLePow
