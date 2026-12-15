module

public import Arithmetic.CoreLib.FinSystemZeroMass
import Arithmetic.CoreLib.NSAddSumMul.FiniteEqPairedEqAdd
import Arithmetic.CoreLib.NSAddSumMul.EqGtEqAddCardMulAverage
import Arithmetic.CoreLib.NSAddSumMul.IsCompactEqGt
import Arithmetic.CoreLib.NSAntiAntitoneLeft.TrivObjVarPathEqLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [Alphabet N] [DecidableEq N]

theorem MetricCone.eq267 {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) : w = x ⊞₂ y := by
  have fn230 : (1 / 2 : ℝ) * dist ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) = dist x y := by
    rw [MetricCone.dist_smul_eq_mul_dist, NNReal.coe_ofNat]
    ring
  rw [box, mid, MetricCone.smul_geodPt_eq_geodPt_smul _ _ _ (by norm_num)]
  exact eq_geodPt2 (by norm_num) (by rw [fn230, dist_comm, h₁]) (by rw [h₂, ← fn230]; norm_num)
theorem FinsetVarPathImp.inner__eq_innerOn_and {K : Type} [Field K] {M : FinSystem.{u} K} (hm : M.totalOf = 1) {Q : VarPath N → Prop}
    (hQ : PlusImpIsTame Q) {F : VarPath N → M.F} (h : FinsetVarPathImp Q F) :
    F VarPath.trivObj = 0 ∧ (∀ x, Q x → (F x).average = 0 ∧ nrm (F x) = x.norm ∧
      (∀ b, FinSystem.dimOf ((F x).step b) = gaussianRealZeroOneRealAbs x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.rescaleBy ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → VarPath.TameAndTame I x x' →
      inner_ (F x) (F x') = VarPath.innerOn I x x' ∧ dist (F x) (F x') = VarPath.distOn I x x' ∧
      ∀ ϑ, finiteEqOfFinite F (ImpImp4.paired x x' ϑ) = ϑ + integralMaxMul (VarPath.distOn I x x') ϑ := by
  refine ⟨NSAddSumMul.zero_eq_zero h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨NSAddSumMul.inner__eq h hx hx' hc, NSAddSumMul.dist_eq_dist10 h hx hx' hc, NSAddSumMul.finiteEq_paired_eq_add h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨NSAddSumMul.average_eq2 h hx hI, NSAddSumMul.nrm_eq_nrm h hx hI, NSAddSumMul.dimOf_step_eq_gaussianReal_norm h hx hI, fun _ => NSAddSumMul.rescaleBy_eq_smul h hQ hx⟩
private theorem lift_posPath2 {I : Finset N} {x : VarPath N} (hx : x.PosPath) (h : x.Tame I) {ϱ : ℝ} (h6 : 0 ≤ ϱ) :
    (x.lift ϱ I).PosPath :=
  ⟨⟨I, h.lift h6⟩, fun t ht => by
    rw [VarPath.lift, ite_eq_left ht, VarPath.fn70, hx.2 _ (by linarith), bot_sup_eq, NSAntiAntitoneLeft.ofCoords_offPart_eq_bot]⟩
theorem FinSystemZeroMass.lift_eq_smul_ofCoords (m : FinSystemZeroMass N) {I : Finset N} {x : VarPath N} (hx : x.PosPath) (h : x.Tame I) (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (VarPath.F (ofCoords I))) ⊞₂ m.F x := by
  have below := (h.tameAnd_lift_and_tameAnd ϱ.2 le_rfl).1
  have top := (h.tameAnd_lift_and_tameAnd le_rfl le_rfl).2.1
  rw [h.lift_zero_eq] at below top
  exact NSAddSumMul.eq_smul4 m.normal (lift_posPath2 hx h ϱ.2) hx (VarPath.posPath (I := I) le_rfl) below
    (h.tameAnd_lift_and_tameAnd ϱ.2 le_rfl).2.1 top fun u hu => VarPath.innerOn_lift_eq_mul h hu ϱ.2
theorem FinSystemZeroMass.rep (m : FinSystemZeroMass N) : Struct41 VarPath.PosPath (finiteEqOfFinite m.F) m.M m.F :=
  ⟨m.mass, (FinsetVarPathImp.inner__eq_innerOn_and m.mass plusImp_posPath_varPath_imp m.normal).1, fun _ _ => rfl⟩
private theorem FinSystemZeroMass.finiteEq_eqGt_move_eq (m : FinSystemZeroMass N) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : ImpImp4 N ρ κ)
    (g : Equiv.Perm (Sample N)) (hs : ∀ i, (s.x i).PosPath) (hg : IsRenaming g) :
    finiteEqOfFinite m.F (s.eqGtDefDefRescaleImpImp (VarPath.move g)) = finiteEqOfFinite m.F s := by
  rw [finiteEq_eq_gt, finiteEq_eq_gt]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact congrArg (· - _) (m.move s.v s.x (fun i => b - s.β i) g hs hg)
private theorem FinSystemZeroMass.finiteEq_eqGt_eq_gt (m : FinSystemZeroMass N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : ImpImp4 N ρ κ) (I I' : Finset N) (x' : VarPath N) (hs : s.AndAnd VarPath.PosPath) (on : s.Supported I) (hx' : x'.PosPath)
    (field137 : x'.Tame I') (hd : Disjoint I I') : finiteEqOfFinite m.F (s.eqGtDefDefRescaleImpImp fun x => x.add x') = finiteEqOfFinite m.F s := by
  have box := NSAddSumMul.eq_gt_eq_add_card_mul_average m.mass hs.2 (m.prod.aux451 hd) (LatticeSystem.closed2_eq_gt_abs _) (LatticeSystem.closed2_eq_gt_abs _)
    (y := fun i => m.F (s.x i)) (z := m.F x') (fun i a => .gen ⟨_, a, hs.1 i, on i, rfl⟩)
    (fun a => .gen ⟨_, a, hx', field137, rfl⟩) s.β
  rw [NSAddSumMul.average_eq2 m.normal hx' field137, mul_zero, add_zero] at box
  rw [finiteEq_eq_gt, finiteEq_eq_gt, ← box]
  simp only [ImpImp4.eqGtDefDefRescaleImpImp, fun i => m.add I I' _ _ (hs.1 i) hx' (on i) field137 hd]
private theorem FinSystemZeroMass.field133 (m : FinSystemZeroMass N) : Struct52 VarPath.PosPath (finiteEqOfFinite m.F) where
  add := finiteEq_finiteEq_finiteEq m.mass _ _
  diag x β hx := by
    rw [finiteEq_eq_gt]
    refine (one_matrix_eq_sum m.mass _ β).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [show (ImpImp4.fn264 x β).x j = x j from rfl, NSAddSumMul.average_eq2 m.normal (hx j) (hx j).1.choose_spec, zero_add]
  mono := finiteEq_le_finiteEq m.mass _ _
  fn103 := finiteEq_aux_le_finiteEq m.mass _ _
  move s g hs := m.finiteEq_eqGt_move_eq s g hs.1
  context := m.finiteEq_eqGt_eq_gt
  raise := finiteEq_defRescale_eq_gt m.mass _ _
theorem FinSystemZeroMass.structUnit (m : FinSystemZeroMass N) : StructUnitFintype VarPath.PosPath (finiteEqOfFinite m.F) m.Δ where
  field133 := m.field133
  struct4 := m.struct4
  unit s i q hq _ _ := finiteEq_eqEq_zero_eq m.mass _ s i q hq
  scale s ξ hξ hs := by
    lift ξ to ℝ≥0 using hξ.le
    have smul : ∀ i, m.F ((s.x i).rescaleBy ξ) = ξ • m.F (s.x i) := fun i =>
      NSAddSumMul.rescaleBy_eq_smul m.normal plusImp_posPath_varPath_imp (hs.1 i) (NNReal.coe_pos.1 hξ).ne'
    rw [finiteEq_eq_gt, finiteEq_eq_gt, ← eq_gt_smul_eq_gt_mul_eq m.mass hs.2]
    simp only [ImpImp4.rescaleBy, smul]
  convex s hs := (convexOn_univ2 m.mass hs.2 fun i => m.F (s.x i)).congr fun β _ => (finiteEq_eq_gt m.F (s.defRescaleByImpImp β)).symm
  pair _ _ _ ϑ hx hx' hc := NSAddSumMul.finiteEq_paired_eq_add m.normal m.mass hx hx' hc ϑ

theorem add_sum_mul_sub_le_and_nonnegZero {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (tendstoAtTop : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ NonnegZeroLe2 v sh w ∧
      d i ≤ sumMulLog v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ NonnegZeroLe2 v sh w ∧ d' ≤ sumMulLog v w := by
  refine NSAddSumMul.add_sum_mul_sub (l := l ×ˢ 𝓝[>] (0 : ℝ)) (J := fun p => J p.1) (d := fun p => d p.1)
    (e := Prod.snd) (fun β => (tendstoAtTop β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually self_mem_nhdsWithin] with p hp hε using hp _ hε
theorem sumMul_le {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, NonnegZeroLe2 v sh w → sumMulLog v w ≤ C :=
  let ⟨C, hC⟩ := NSAddSumMul.isCompact_eqGt.bddAbove_image (NSAddSumMul.eq_gt_sumMul v).continuousOn
  ⟨C, fun _ w h => hC ⟨w, NSAddSumMul.mem_eqGt h, rfl⟩⟩
theorem sumMul_unit_bool_eq {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : NonnegZeroLe2 (fun _ _ => 1) sh w) :
    sumMulLog (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have row : w () false = 1 - w () true := by linarith [h.row (), Fintype.sum_bool (w ())]
  simpa [sumMulLog, row, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] using
    Real.binEntropy_le_log_two (p := w () true)
theorem Struct52.sum_le3 {Q : VarPath N → Prop} {f : ImpImpImpStructure N} (h : Struct52 Q f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ) (c : ρ → κ) (hs : s.AndAnd Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  rw [← h.diag (fun j => s.x (c j)) _ fun j => hs.1 _]
  refine h.mono s _ 1 1 (.of fun i j => if i = c j then 1 else 0) hs
    ⟨fun j => hs.1 _, fun j => ⟨j, fun _ => rfl⟩⟩ (one_mul _) (one_mul _) ?_ fun i j hq => ?_
  · ext j' j
    simp [ImpImp4.fn264, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by simpa using hq
    exact ⟨rfl, le_rfl⟩

end CoreLib
