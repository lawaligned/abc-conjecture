module

public import Arithmetic.CoreLib.ModP.MapEndAuxMulAddSubOneZeroLe
public import Arithmetic.CoreLib.ModP.PredOfExistsImpIdem
public import Arithmetic.CoreLib.ModP.TendstoEqGtAtTop

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFibreFinsetOne
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section Sec129
omit [CharP K p] [IsAlgClosed K]
theorem ptEmb_eq_zero_zMod_eq_zero : ptEmb (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
theorem ptEmb_eq_one_zMod_eq_one : ptEmb (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
theorem ptEmb_eq_infty_eq_infty : ptEmb (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def fn6 : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem card_onePoint_zMod_eq_add_one : (fn6 p).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨(0 : ZMod p), (1 : ZMod p), _, by simp, OnePoint.coe_ne_infty _,
    OnePoint.coe_ne_infty _, by unfold fn6; congr⟩

open Classical in
theorem map_ptEmb_eq_zero : (fn6 p).map (ptEmb (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  ext v
  simp only [fn6, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    ptEmb_eq_zero_zMod_eq_zero, ptEmb_eq_one_zMod_eq_one, ptEmb_eq_infty_eq_infty, eq_comm]
end Sec129

theorem zeroOne_imp_pred_step {L : OnePoint K → bool2 M} (hL : NeImpOpposite p L) (ha : PtEmbLawOnEq p L) (j : ℕ) :
    ∃ S : SpecialLinearGroupFinImp M, (∀ y, ZeroOneAnd L y → ∀ a, S.Pred (y.step a)) ∧
      (∀ i : ℤ, S.toImpIdemMulEqNe.iSupGeDef i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toImpIdemMulEqNe.iSupGeDef i).mapEnd (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toImpIdemMulEqNe.ltLt i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have o1 : RFiltration.Opposite (L (0 : K)) (L OnePoint.infty) :=
    ptEmb_eq_zero_zMod_eq_zero (K := K) p ▸ hL.opposite2 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ : RFiltration.Opposite (L (1 : K)) (L OnePoint.infty) :=
    ptEmb_eq_one_zMod_eq_one (K := K) p ▸ hL.opposite2 (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₂ : RFiltration.Opposite (L (1 : K)) (L (0 : K)) :=
    ptEmb_eq_one_zMod_eq_one (K := K) p ▸ ptEmb_eq_zero_zMod_eq_zero (K := K) p ▸ hL.opposite2 (1 : ZMod p) (0 : ZMod p) (by simp)
  have a₀ : ∀ a, (L (0 : K)).lawOn {a} = 0 := ptEmb_eq_zero_zMod_eq_zero (K := K) p ▸ ha (0 : ZMod p)
  have a₁ : ∀ a, (L (1 : K)).lawOn {a} = 0 := ptEmb_eq_one_zMod_eq_one (K := K) p ▸ ha (1 : ZMod p)
  obtain ⟨G, ge, lt, fn26⟩ := aux496 o1 (inv_pos.2 pos)
  simp only [← div_eq_mul_inv, a₀, forall_const] at ge lt
  have ge' : ∀ i : ℤ, G.iSupGeDef (-i) = (L (0 : K)).step (-(i / p ^ j)) := fun i => by rw [ge, Int.cast_neg, neg_div]
  let P : ℤ → subUnitAbbrev M := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := fun i i' h => (L (1 : K)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)
  obtain ⟨k₁, k₂⟩ := mapEnd_aux_mulAdd_sub_one_zero_le G P anti fun n i => by
    simpa only [P, Int.cast_sub, Int.cast_natCast, sub_div] using
      hL.mulAdd_sub_one p ha j G (fun i => ⟨ge i, lt i⟩) n (i / p ^ j)
  obtain ⟨S, rfl, flag, predPred⟩ := pred_of_exists_impIdem G P anti (fun i => lt i ▸ o₁.isCompl5 (a₁ _))
    (fun i => ge' i ▸ o₂.isCompl5 (a₁ _)) k₁ k₂
  obtain ⟨S, rfl⟩ := S.aux497
  refine ⟨S, fun y hy a => predPred _ (fn26 _ (hy.2.1 a)) (fun i => ?_) fun i => ?_, ge, flag, lt⟩
  · rw [lt]
    exact (o₁.pred_iff2 _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge']
    exact (o₂.pred_iff2 _).1 (hy.1 a).symm _ (a₁ _)

theorem dist_inv_smul_le {L : Type*} [ValLattice L] {x w : RFiltration L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(totalOf L) / Q := by
  have pos : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [RFiltration.smul_step_step (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  rw [mul_div_right_comm]
  refine RFiltration.dist_le_mul_sqrt_totalOf (by positivity) (fun a => ?_) fun a => ?_
  · rw [step, RFiltration.aux_step_eq_step_sub]
    refine x.anti ?_
    rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact Int.le_ceil _
  · rw [RFiltration.aux_step_eq_step_sub, step]
    refine x.anti ?_
    rw [div_le_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith [Int.ceil_lt_add_one (a * Q - 1 / 2 - 1 / 2)]

omit [IsAlgClosed K] in
theorem pred_zero_bool_step (S : ImpIdem M) (a : ℝ) : S.Pred ((0 : bool2 M).step a) := by
  rw [RFiltration.zero_rFiltration_step_zero]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact ⟨fun _ => (LatticeSystem.Sub.bot_sub_mapEnd_eq _).le, fun _ => ⟨(LatticeSystem.Sub.bot_sub_mapEnd_eq _).le, (LatticeSystem.Sub.bot_sub_mapEnd_eq _).le⟩⟩

theorem frobLimit_map_ptEmb_defMul (S : SpecialLinearGroupFinImp M) (s : OnePoint (ZMod p)) :
    frobLimit p ((fn6 p).map (ptEmb p)) S.defMulAddField (ptEmb p s) = S.defMulAddField (ptEmb p s) := by
  obtain ⟨field32, line⟩ := eqGt_eq_card_mul_sub_and_zero (fn6 p) 1 (by norm_num [card_onePoint_zMod_eq_add_one]) le_rfl
  have one : eqGtAbbrev (fn6 p) 1 = 1 := NNReal.eq (by rw [field32, card_onePoint_zMod_eq_add_one]; norm_num)
  have := S.frobLimit_eq_eq_gt p (fn6 p) (fun _ => 0) (fun _ _ => pred_zero_bool_step _) (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) s
  rw [show fn88 _ _ = 1 from one, show abbrevFinsetOnePoint _ _ = id from line (one_pos.trans_eq one.symm), frobLimit_eq_gt_zero] at this
  simpa using this

theorem frobLimit_map_ptEmb_eq_gt_ge_zero (S : SpecialLinearGroupFinImp M) (j : ℕ) (s : OnePoint (ZMod p)) :
    frobLimit p ((fn6 p).map (ptEmb p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.defMulAddField v) (ptEmb p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.defMulAddField (ptEmb p s) := by
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := frobLimit_map_ptEmb_eq p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.defMulAddField v) (ptEmb p s) (fn6 p) j
  simp only [(ptEmb_eq_ptEmb_and p j s).1, smul_smul, mul_inv_cancel₀ ne, one_smul] at this
  rw [← frobLimit_map_ptEmb_defMul p S s, this, smul_smul, inv_mul_cancel₀ ne, one_smul]

theorem aux497 {L : OnePoint K → bool2 M} (hL : NeImpOpposite p L) (ha : PtEmbLawOnEq p L) (j : ℕ) :
    ∃ S : SpecialLinearGroupFinImp M, (∀ y, ZeroOneAnd L y → ∀ a, S.Pred (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.defMulAddField (ptEmb p s)) (L (ptEmb p s)) ≤ 3 / 2 * √M.totalOf / p ^ j := by
  obtain ⟨S, predPred, f₀, f₁, f₂⟩ := zeroOne_imp_pred_step p hL ha j
  have pos : (0 : ℝ≥0) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have imp2 : ∀ v ∈ (fn6 p).map (ptEmb (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.defMulAddField v) (L v) ≤ 1 / 2 * √M.totalOf / p ^ j := fun v fn94 => by
    refine (dist_inv_smul_le pos fun a => ?_).trans_eq (by simp [FinSystem.totalOf_eq])
    simp only [map_ptEmb_eq_zero, Finset.mem_insert, Finset.mem_singleton] at fn94
    push_cast
    rcases fn94 with rfl | rfl | rfl
    · rw [S.defMul_zero_eq_eqEq, ImpIdemMulEqNe.step_eq_iSup_sub, f₀]
    · rw [S.defMul_one_step_eq, f₁]
    · rw [S.defMul_infty_eq, ImpIdemMulEqNe.step_eq_ltLt_sub, f₂, Int.cast_neg, neg_div, neg_neg]
  refine ⟨S, predPred, fun s => ?_⟩
  rw [← frobLimit_map_ptEmb_eq_gt_ge_zero, ← hL.field124 s, ← map_ptEmb_eq_zero p]
  refine (dist_frobLimit_le_sum_mem_dist p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ imp2).trans_eq ?_)
  rw [Finset.card_map, card_onePoint_zMod_eq_add_one, nsmul_eq_mul]
  push_cast
  ring
end CoreLib.ModP.NSFibreFinsetOne
