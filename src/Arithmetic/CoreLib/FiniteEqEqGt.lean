module

public import Arithmetic.CoreLib.GaussianRealZeroOneRealAbs
import Arithmetic.CoreLib.NSAlongEqGt.IntegralDimOfEqGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity NSAlongEqGt2
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : FinSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem finiteEq_eq_gt {N : Type} [Alphabet N] [DecidableEq N] (F : VarPath N → M.F) (s : ImpImp4 N ρ κ) :
    finiteEqOfFinite F s = fn254 s.v (fun i => F (s.x i)) s.β := by
  rw [finiteEqOfFinite, dite_eq_left (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.totalOf = 1) (fn94 : ExistsEqOne v)
include hm fn94
theorem integrable_dimOf2 (y : κ → M.F) (β : κ → ℝ) : Integrable (dimOfEqGt v y β) :=
  dimOf_eq_sub_lt hm fn94 y β ▸ RFiltration.integrable_eq_gt_step_sub_lt_zero _
theorem eq_gt_aux_zero (y : κ → M.F) (β : κ → ℝ) : fn254 v y β = fn254 v (fun i => (y i).aux30 (β i)) 0 := by
  rw [eq_ofData_average hm fn94, eq_ofData_average hm fn94]
  congr 1
  ext1
  funext b
  simp only [ofData_step_eq_iSup, RFiltration.aux_step_eq_step_sub, Pi.zero_apply, sub_zero]
private theorem sub_le_sum_dist (y y' : κ → M.F) (β : κ → ℝ) : fn254 v y β - fn254 v y' β ≤ ∑ i, dist (y i) (y' i) := by
  have int : ∀ i, Integrable fun b => ModularVal.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) := fun i =>
    RFiltration.integrable_eq_gt_rel ((y i).aux30 (β i)) ((y' i).aux30 (β i))
  calc fn254 v y β - fn254 v y' β = ∫ b, (dimOfEqGt v y β b - dimOfEqGt v y' β b) :=
        (integral_sub (integrable_dimOf2 hm fn94 y β) (integrable_dimOf2 hm fn94 y' β)).symm
    _ ≤ ∫ b, ∑ i, ModularVal.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) :=
        integral_mono ((integrable_dimOf2 hm fn94 y β).sub (integrable_dimOf2 hm fn94 y' β))
          (integrable_finsetSum _ fun i _ => int i)
          fun b => (sub_sub_sub_cancel_right _ _ _).trans_le (dimOf_iSup_sub_dimOf_iSup_le_sum v _ _)
    _ ≤ ∑ i, dist (y i) (y' i) := by
        rw [integral_finsetSum _ fun i _ => int i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← RFiltration.dist_aux_eq_dist2 (y i) (y' i) (β i)]
        exact RFiltration.integral_rel_step_le (L := M.Sub Unit) hm ((y i).aux30 (β i)) ((y' i).aux30 (β i))
theorem abs_sub_abs_le_sum_dist (y y' : κ → M.F) (β : κ → ℝ) : |fn254 v y β - fn254 v y' β| ≤ ∑ i, dist (y i) (y' i) :=
  abs_sub_le_iff.2 ⟨sub_le_sum_dist hm fn94 y y' β, by simpa only [dist_comm] using sub_le_sum_dist hm fn94 y' y β⟩
theorem eq_gt_smul_eq_gt_mul_eq (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    fn254 v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * fn254 v y β := by
  rw [eq_ofData_average hm fn94, eq_ofData_average hm fn94, ofData_eq_gt_smul, RFiltration.smul_average_eq_mul]
theorem convexOn_univ2 (y : κ → M.F) : ConvexOn ℝ Set.univ (fn254 v y) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have le := RFiltration.average_le_average
    (ofData_eq_gt_mul fn94 y β β' (NNReal.coe_pos.1 hs).ne' (NNReal.coe_pos.1 ht).ne' hst)
  rwa [RFiltration.average_eq_average_add_average, RFiltration.smul_average_eq_mul, RFiltration.smul_average_eq_mul, ← eq_ofData_average hm, ← eq_ofData_average hm, ← eq_ofData_average hm] at le
end

theorem unit_bool_eq_gt (hm : M.totalOf = 1) (y y' : M.F) (ϑ : ℝ) :
    fn254 (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂(RFiltration.joint y y') := by
  have fn94 : ExistsEqOne (fun (_ : Unit) (_ : Bool) => (1 : ℤ)) := fun _ => ⟨true, fun _ => rfl⟩
  have along_unit_eq_gt_one_eq : ∀ U : M.Sub Unit, LatticeSystem.Sub.along (fun _ : Unit => ((1 : ℤ) : K)) U = U := fun U =>
    (congrArg U.map (by ext; simp)).trans (LatticeSystem.Sub.map_one_matrix_eq U)
  have field91 : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  rw [eq_ofData_average hm fn94, RFiltration.average, RFiltration.lawOn_eq _ (μ := (RFiltration.joint y y').map fun p => max p.1 (p.2 + ϑ)) fun b => ?_,
    integral_map field91.aemeasurable (by fun_prop)]
  have step : (ofDataEqGtISupEq fn94 (fun b => if b then y' else y) fun b => if b then ϑ else 0).step b =
      y'.step (b - ϑ) ⊔ y.step b := by
    refine (ofData_step_eq_iSup fn94 _ _ b).trans ?_
    simp only [iSupAlongEq, along_unit_eq_gt_one_eq, iSup_bool_eq, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  have pre : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici b =
      Set.Ici b ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (b - ϑ) := by
    ext p
    simp
  have union := measureReal_union_add_inter (μ := RFiltration.joint y y') (s := Set.Ici b ×ˢ Set.univ)
    (t := Set.univ ×ˢ Set.Ici (b - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
  rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, RFiltration.joint_real_ici_eq_step, RFiltration.joint_real_ici_univ,
    RFiltration.joint_real_univ_ici] at union
  rw [map_measureReal_apply field91 measurableSet_Ici, pre, step, sup_comm]
  linarith [ModularVal.modular (y.step b) (y'.step (b - ϑ))]
theorem one_matrix_eq_sum [DecidableEq ρ] (hm : M.totalOf = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    fn254 (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).average + β j) := by
  have e : ∀ j, (y j).average + β j = ((y j).aux30 (β j)).average := fun j => by
    rw [RFiltration.aux_average_eq_average, show totalOf (M.Sub Unit) = 1 from hm, mul_one]
  simp only [e]
  simp only [RFiltration.average_eq_integral_step]
  rw [← integral_finsetSum _ fun j _ => RFiltration.integrable_eq_gt_step_sub_lt_zero _]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [dimOfEqGt, dimOf_iSup_one_matrix, Finset.sum_sub_distrib, show totalOf (M.Sub Unit) = 1 from hm]
  congr 1
  split_ifs <;> simp

theorem tendsto_eq_gt_dimOf2 {I : Type*} (l : Filter I) {A : Type} (M : I → FinSystem.{u} K) (hM : ∀ i, (M i).totalOf = 1)
    (y : ∀ i, A → (M i).F) (N : FinSystem.{u} K) (hN : N.totalOf = 1) (z : A → N.F) (field57 : ∀ a b, (z a).lawOn {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      ExistsEqOne v → Tendsto (fun i => fn254 v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (fn254 v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FinSystem.dimOf (iSupAlongEq v fun k => (a k).elim ⊤ (oneStepCoreLib (y i)))) l
      (𝓝 (FinSystem.dimOf (iSupAlongEq v fun k => (a k).elim ⊤ (oneStepCoreLib z)))) := by
  classical
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  let a' : κ ⊕ ρ → Option A := Sum.elim (fun k => (a k).map Prod.fst) fun _ => none
  have read : ∀ {P : FinSystem.{u} K} (x : A → P.F), FinSystem.dimOf (iSupAlongEq v fun k => (a k).elim ⊤ (oneStepCoreLib x)) =
      dimOfEqGt2 v (fun k => (a' (.inl k)).elim 0 x) β 0 := fun x => by
    rw [dimOfEqGt2]
    congr 2
    funext k
    rcases hk : a k with _ | p <;> simp [β, a', hk, oneStepCoreLib, RFiltration.zero_rFiltration_step_zero]
  simp only [read]
  refine tendsto_eq_gt_zero (fun i => antitone_dimOf _ _ _) (antitone_dimOf _ _ _)
    (continuousAt_dimOf _ _ _ fun k => ?_) fun s t => ?_
  · rcases hk : a k with _ | p
    · refine (continuousAt_const (y := val (⊤ : N.Sub Unit))).congr ?_
      filter_upwards [gt_mem_nhds (show 0 - β k < 0 by simp [β, hk])] with c hc
      simp [a', hk, RFiltration.zero_rFiltration_step_zero, hc.le]
    · exact RFiltration.continuousAt_eq_gt_step _ (by simpa [a', hk] using field57 _ _)
  · simp only [fun i => integral_dimOf_eq_gt (hM i) v (y := fun k => (a' k).elim 0 (y i)) (fun _ => rfl),
      integral_dimOf_eq_gt hN v (y := fun k => (a' k).elim 0 z) fun _ => rfl]
    exact ((h _ a' _ (existsEq_fromCols_one_matrix v)).sub (h _ a' _ (existsEq_fromCols_one_matrix v))).const_sub _

section Laws
variable {N : Type} [Alphabet N] [DecidableEq N] {M : FinSystem.{u} ℚ} (hm : M.totalOf = 1) (Q : VarPath N → Prop)
  (F : VarPath N → M.F)
include hm
omit hm [Fintype κ] [DecidableEq N] in
private theorem dimOf_eq_gt_elim_eq_dimOf_eq {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : ImpImp4 N ρ κ)
    (s' : ImpImp4 N ρ' κ') (b : ℝ) : dimOfEqGt t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      dimOfEqGt s.v (fun i => F (s.x i)) s.β b + dimOfEqGt s'.v (fun i => F (s'.x i)) s'.β b +
        (FinSystem.dimOf (iSupAlongEq t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (FinSystem.dimOf (iSupAlongEq s.v fun i => (F (s.x i)).step (b - s.β i)) +
            FinSystem.dimOf (iSupAlongEq s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [dimOfEqGt, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring
theorem finiteEq_finiteEq_finiteEq {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : ImpImp4 N ρ κ)
    (s' : ImpImp4 N ρ' κ') (h : s.AndAnd Q) (h' : s'.AndAnd Q) :
    finiteEqOfFinite F (s.aux16 s') = finiteEqOfFinite F s + finiteEqOfFinite F s' := by
  rw [finiteEq_eq_gt, finiteEq_eq_gt, finiteEq_eq_gt, fn254, fn254, fn254,
    ← integral_add (integrable_dimOf2 hm h.2 _ _) (integrable_dimOf2 hm h'.2 _ _)]
  refine integral_congr_ae (.of_forall fun b => (dimOf_eq_gt_elim_eq_dimOf_eq F _ s s' b).trans ?_)
  rw [show (s.aux16 s').v = Matrix.fromBlocks s.v 0 0 s'.v from rfl, dimOf_iSup_fromBlocks_zero]
  simp
theorem finiteEq_le_finiteEq {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : ImpImp4 N ρ κ)
    (s' : ImpImp4 N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.AndAnd Q)
    (h' : s'.AndAnd Q) (e : p * p' = 1) (e' : p' * p = 1) (fn94 : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : finiteEqOfFinite F s' ≤ finiteEqOfFinite F s := by
  have card : (Fintype.card ρ' : ℝ) = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rw [e, e', Matrix.trace_one, Matrix.trace_one] at this
    exact_mod_cast this
  rw [finiteEq_eq_gt, finiteEq_eq_gt]
  refine integral_mono (integrable_dimOf2 hm h'.2 _ _) (integrable_dimOf2 hm h.2 _ _) fun b => ?_
  rw [dimOfEqGt, dimOfEqGt, card, fn94, Matrix.mul_assoc, ← iSup_map_castMat_eq]
  refine sub_le_sub_right ((dimOf_eq_map_le_dimOf _ _).trans (dimOf_le_dimOf2 (iSup_mul_le_iSup _ _ fun i i' h6 => ?_))) _
  rw [(hq i i' h6).1]
  exact (F (s'.x i')).anti (sub_le_sub_left (hq i i' h6).2 b)
theorem finiteEq_aux_le_finiteEq {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : ImpImp4 N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : ImpImp4 N ρ' κ') (h : s.AndAnd Q) (h' : s'.AndAnd Q) (h'' : (s.fn246 w s').AndAnd Q) :
    finiteEqOfFinite F (s.aux16 s') ≤ finiteEqOfFinite F (s.fn246 w s') := by
  rw [finiteEq_finiteEq_finiteEq hm Q F s s' h h', finiteEq_eq_gt, finiteEq_eq_gt, finiteEq_eq_gt, fn254, fn254, fn254,
    ← integral_add (integrable_dimOf2 hm h.2 _ _) (integrable_dimOf2 hm h'.2 _ _)]
  refine integral_mono ((integrable_dimOf2 hm h.2 _ _).add (integrable_dimOf2 hm h'.2 _ _))
    (integrable_dimOf2 hm h''.2 _ _) fun b => le_of_le_of_eq ?_ (dimOf_eq_gt_elim_eq_dimOf_eq F _ s s' b).symm
  exact le_add_of_nonneg_right (sub_nonneg.2 (dimOf_iSup_eq_gt_inl_add_dimOf s.v w s'.v
    fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)))
theorem finiteEq_defRescale_eq_gt [DecidableEq ρ] (s : ImpImp4 N ρ κ) (c : ℝ) (h : s.AndAnd Q) :
    finiteEqOfFinite F (s.defRescaleByImpImp fun i => s.β i + c) = finiteEqOfFinite F s + Fintype.card ρ * c := by
  have fn94 : ExistsEqOne s.v := h.2
  rw [finiteEq_eq_gt, finiteEq_eq_gt, eq_ofData_average hm fn94, mul_comm, ← totalOf_sub_eq_card hm, ← RFiltration.aux_average_eq_average, ← ofData_eq_gt_add]
  exact eq_ofData_average hm fn94 _ _
theorem finiteEq_eqEq_zero_eq [DecidableEq κ] (s : ImpImp4 N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    finiteEqOfFinite F (s.eqEqEq2 i q 0) = finiteEqOfFinite F s := by
  rw [finiteEq_eq_gt, finiteEq_eq_gt]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [dimOfEqGt, iSupAlongEq, ImpImp4.eqEqEq2, add_zero, ite_self]
  congr 2
  refine iSup_congr fun i' => ?_
  split_ifs
  · simpa only [Int.cast_mul] using along_eq_gt_mul (Int.cast_ne_zero.2 hq) _ _
  · rfl
end Laws

end CoreLib
