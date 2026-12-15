module

public import Arithmetic.CoreLib.FinSystemZeroMass.InnerEqInnerOnAnd
import Arithmetic.CoreLib.NSEqGtElim.GaussianRealZeroOneMapEqGtMul
import Arithmetic.CoreLib.NSEqGtElim.TendstoEqGtDimOfEqGtElim
import Arithmetic.CoreLib.RFiltration.IntegrableEqGtStepSubLtZero
import Arithmetic.CoreLib.NSAverage.IntegrableEqGtMax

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

namespace Struct41
variable {Q : VarPath N → Prop} {J : ImpImpImpStructure N} {Δ : ℕ → ImpImpImpStructure N} {M : FinSystem.{0} ℚ} {F : VarPath N → M.F}
  (r : Struct41 Q J M F) (hQ : PlusImpIsTame Q) (h : StructUnitFintype Q J Δ)

omit [DecidableEq N] in
private theorem paired_andAnd {x x' : VarPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (ImpImp4.paired x x' ϑ).AndAnd Q :=
  ⟨fun b => by cases b <;> assumption, fun _ => ⟨true, fun _ => rfl⟩⟩

include r in
private theorem eq_gt_eq5 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (fn94 : ExistsEqOne v)
    {x : κ → VarPath N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) : fn254 v (fun i => F (x i)) β = J ⟨v, x, β⟩ :=
  (finiteEq_eq_gt F ⟨v, x, β⟩).symm.trans (r.deg _ ⟨hx, fn94⟩)

include r h in
private theorem zero_average_eq_zero {x : VarPath N} (hx : Q x) : (F x).average = 0 := by
  have deg := r.eq_gt_eq5 (v := (1 : Matrix Unit Unit ℤ)) (fun j => ⟨j, fun _ => rfl⟩) (x := fun _ => x) (fun _ => hx) 0
  have diag := h.field133.diag (fun _ : Unit => x) 0 fun _ => hx
  rw [one_matrix_eq_sum r.mass] at deg
  simpa using deg.trans diag

include r hQ h
theorem paired_eq_paired3 {x x' : VarPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (ImpImp4.paired x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ RFiltration.joint (F x) (F x') := by
  have snd := RFiltration.integrable_eq_gt_joint (F x) (F x')
  have h8 : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (RFiltration.joint (F x) (F x')) := snd.add (integrable_const ϑ)
  have subSub : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (RFiltration.joint (F x) (F x')) :=
    NSAverage.integrable_eq_gt_zero ((RFiltration.integrable_eq_gt_one_joint (F x) (F x')).sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  have deg : J (ImpImp4.paired x x' ϑ) = ∫ p, max p.1 (p.2 + ϑ) ∂ RFiltration.joint (F x) (F x') := by
    rw [← r.deg _ (paired_andAnd hx hx' ϑ), finiteEq_eq_gt, ← unit_bool_eq_gt r.mass]
    simp only [ImpImp4.paired, apply_ite F]
  simp only [deg, split]
  rw [integral_add h8 subSub, integral_add snd (integrable_const ϑ), ← RFiltration.average_eq_integral_joint, r.zero_average_eq_zero h hx',
    integral_const, RFiltration.joint_real_univ_eq, FinSystem.totalOf_eq, r.mass, one_smul, zero_add]

private theorem lawOn_eq_gaussianReal_zero_one_map_eq {x : VarPath N} (hx : Q x) :
    (F x).lawOn = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine NSEqGtElim.lawOn_eq_gaussianReal_zero fun ϑ => add_left_cancel (a := ϑ) ?_
  rw [← NSEqGtElim.integral_max_one_sub_zero_joint_zero, ← r.zero, ← r.paired_eq_paired3 hQ h hx hQ.zero, h.pair I _ _ ϑ hx hQ.zero hI.tameAnd_trivObj,
    hI.distOn_trivObj_eq_norm]

theorem dimOf_step_eq_gaussianReal_norm {x : VarPath N} (hx : Q x) (b : ℝ) : FinSystem.dimOf ((F x).step b) = gaussianRealZeroOneRealAbs x.norm b := by
  rw [← FinSystem.eq_dimOf, ← RFiltration.real_ici_eq_step, r.lawOn_eq_gaussianReal_zero_one_map_eq hQ h hx, NSEqGtElim.gaussianReal_zero_one_map_eq_gt_mul]
theorem lawOn_eq_zero2 {x : VarPath N} (hx : Q x) (h0 : x ≠ VarPath.trivObj) (b : ℝ) : (F x).lawOn {b} = 0 := by
  rw [r.lawOn_eq_gaussianReal_zero_one_map_eq hQ h hx, NSEqGtElim.gaussianReal_zero_one_map (mt (hQ.plus hx).norm_eq_zero_iff_eq_trivObj.1 h0)]

private theorem paired_sub_eq {x x' : VarPath N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (h6 : 0 ≤ ϑ) :
    J (ImpImp4.paired x x' ϑ) - ϑ = RFiltration.fn87 (F x) (F x') ϑ := by
  rw [r.paired_eq_paired3 hQ h hx hx', RFiltration.eq_sub _ _ _ h6, add_sub_cancel_left]

theorem dist_pow_eq_pow_add {x x' : VarPath N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (ImpImp4.paired x x' ϑ) - ϑ) + (J (ImpImp4.paired x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (ImpImp4.paired x x' ϑ) - ϑ) + (J (ImpImp4.paired x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => RFiltration.fn87 (F x) (F x') ϑ + RFiltration.fn87 (F x') (F x) ϑ)
      (fun ϑ => (J (ImpImp4.paired x x' ϑ) - ϑ) + (J (ImpImp4.paired x' x ϑ) - ϑ)) (Set.Ioi 0) := fun ϑ h6 => by
    simp only [r.paired_sub_eq hQ h hx hx' (le_of_lt h6), r.paired_sub_eq hQ h hx' hx (le_of_lt h6)]
  refine ⟨((RFiltration.integrableOn_ioi_zero3 _ _).add (RFiltration.integrableOn_ioi_zero3 _ _)).congr_fun e measurableSet_Ioi, ?_⟩
  have pos : ∀ (y y' : M.F) ϑ, 0 ≤ RFiltration.fn87 y y' ϑ := fun _ _ _ => integral_nonneg fun _ => ModularVal.zero_le_rel _ _
  rw [← setIntegral_congr_fun measurableSet_Ioi e, RFiltration.dist_eq_sqrt_mul_integral_ioi_zero,
    Real.sq_sqrt (mul_nonneg two_pos.le (integral_nonneg fun _ => add_nonneg (pos ..) (pos ..)))]
theorem paired_le2 {x x' : VarPath N} (hx : Q x) (hx' : Q x') : J (ImpImp4.paired x x' 0) ≤ dist (F x) (F x') := by
  have e := r.paired_sub_eq hQ h hx hx' le_rfl
  simp only [sub_zero, RFiltration.fn87] at e
  exact e.trans_le (RFiltration.integral_rel_step_le (L := M.Sub Unit) r.mass _ _)
theorem dist_eq_distOn {I : Finset N} {x x' : VarPath N} (hx : Q x) (hx' : Q x') (hc : VarPath.TameAndTame I x x') :
    dist (F x) (F x') = VarPath.distOn I x x' := by
  have comm : VarPath.distOn I x' x = VarPath.distOn I x x' := by
    simp only [VarPath.distOn, sub_sq_comm (x.heightFn I _)]
  have sq := (r.dist_pow_eq_pow_add hQ h hx hx').2
  simp only [h.pair I _ _ _ hx hx' hc, h.pair I _ _ _ hx' hx hc.symm, add_sub_cancel_left, comm,
    NSEqGtElim.mul_integral_ioi_zero] at sq
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 sq
theorem average_eq2 {x : VarPath N} (hx : Q x) : (F x).average = 0 ∧ nrm (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨r.zero_average_eq_zero h hx, by rw [nrm, ← r.zero, r.dist_eq_distOn hQ h hx hQ.zero hI.tameAnd_trivObj, hI.distOn_trivObj_eq_norm]⟩
theorem rescaleBy_eq_smul {x : VarPath N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.rescaleBy ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.tameAnd_rescaleBy_field pos one_pos
  have field16 := hI.distOn_rescaleBy_field_eq pos one_pos
  rw [VarPath.rescaleBy_one_eq] at chain field16
  refine NSEqGtElim.eq_smul2 ?_ ?_
  · rw [(r.average_eq2 hQ h (hQ.scale hx pos)).2, (r.average_eq2 hQ h hx).2, (hQ.plus hx).rescaleBy_norm_eq_mul pos]
  · rw [r.dist_eq_distOn hQ h (hQ.scale hx pos) hx chain, field16, (r.average_eq2 hQ h hx).2]
theorem tendsto_eq_gt_dimOf_eq_eval_oneStep {I : Type*} (l : Filter I) (Q' : VarPath N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' VarPath.trivObj)
    (M' : I → FinSystem.{0} ℚ) (hM' : ∀ i, (M' i).totalOf = 1) (F' : ∀ i, VarPath N → (M' i).F)
    (h0 : ∀ i, F' i VarPath.trivObj = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 N ρ κ), s.AndAnd Q' →
      Tendsto (fun i => finiteEqOfFinite (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : AbsAbs ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => FinSystem.dimOf (M := M' i) (w.eval (oneStepCoreLib2 Q' (F' i)))) l
      (𝓝 (FinSystem.dimOf (M := M) (w.eval (oneStepCoreLib2 Q' F)))) := by
  refine AbsAbs.tendsto_eq_gt_dimOf_eq_gt_dimOf l M' _ M _ (fun v a => ?_) w
  refine NSEqGtElim.tendsto_eq_gt_dimOf_eq_gt_elim l M' hM' (fun i (x : {x // Q' x}) => F' i x.1) M r.mass (fun x => F x.1)
    (fun x => x.1 = VarPath.trivObj) (a₀ := ⟨_, z⟩) rfl (fun i x hx => by rw [hx, h0]) (fun x hx => by rw [hx, r.zero])
    (fun x hx => r.lawOn_eq_zero2 hQ h (le _ x.2) hx) (fun v c β fn94 => ?_) v a
  rw [r.eq_gt_eq5 fn94 fun k => le _ (c k).2]
  simpa only [finiteEq_eq_gt] using lim ⟨v, fun k => (c k).1, β⟩ ⟨fun k => (c k).2, fn94⟩

private theorem dimOf_eq_gt_elim {arg48 : Type} (x x' : arg48 → VarPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    {a₀ : arg48} (z : x a₀ = VarPath.trivObj) (z' : ∀ a, x a = VarPath.trivObj → x' a = VarPath.trivObj)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → arg48) (β : κ → ℝ),
      ExistsEqOne v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (arg48 × ℝ)) :
    FinSystem.dimOf (M := M) (LatticeSystem.Sub.fn46 v fun i => (a i).elim ⊤ (oneStepCoreLib fun c => F (x' c))) =
      FinSystem.dimOf (M := M) (LatticeSystem.Sub.fn46 v fun i => (a i).elim ⊤ (oneStepCoreLib fun c => F (x c))) := by
  refine tendsto_const_nhds_iff.1 (NSEqGtElim.tendsto_eq_gt_dimOf_eq_gt_elim (⊤ : Filter Unit) (fun _ => M) (fun _ => r.mass)
    (fun _ c => F (x' c)) M r.mass (fun c => F (x c)) (fun c => x c = VarPath.trivObj) z
    (fun _ c hc => by rw [z' c hc, r.zero]) (fun c hc => by rw [hc, r.zero])
    (fun c hc => r.lawOn_eq_zero2 hQ h (hx c) hc) (fun w c β hw => ?_) v a)
  rw [r.eq_gt_eq5 hw fun k => hx (c k), r.eq_gt_eq5 hw fun k => hx' (c k), e w c β hw]
  exact tendsto_const_nhds
theorem dimOf_eq_gt_step {arg48 : Type} (x x' : arg48 → VarPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = VarPath.trivObj ∧ x' a = VarPath.trivObj) (z' : ∀ a, x a = VarPath.trivObj ↔ x' a = VarPath.trivObj)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → arg48) (β : κ → ℝ),
      ExistsEqOne v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → arg48) (b : κ → ℝ) :
    FinSystem.dimOf (M := M) (LatticeSystem.Sub.fn46 v fun i => (F (x' (a i))).step (b i)) =
      FinSystem.dimOf (M := M) (LatticeSystem.Sub.fn46 v fun i => (F (x (a i))).step (b i)) :=
  r.dimOf_eq_gt_elim hQ h x x' hx hx' z.choose_spec.1 (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem aux228 : ∃ (M' : FinSystem.{0} ℚ) (F' : VarPath N → M'.F), Struct41 Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.exists2 (fn92 Q F') ι = Set.univ := by
  have pred5 := FinSystem.fintypeSub_appEq (M := M) (𝒰 := fn92 Q F)
  have lift : ∀ x, ∃ y, Q x → FinSystem.fn101 (M.appEqOneMap_sup'Eq (fn92 Q F)) (pred5 Unit) y = F x := fun x => by
    by_cases hx : Q x
    · obtain ⟨y, hy⟩ := FinSystem.range_appEq_fintypeSub_unit.ge fun a =>
        FinSystem.mem_exists4 (𝒰 := fn92 Q F) (.gen ⟨x, a, hx, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose F' hF' using lift
  have step : ∀ x a, Q x → (M.appEqOneMap_sup'Eq (fn92 Q F)).app Unit ((F' x).step a) = (F x).step a := fun x a hx => by
    rw [← hF' x hx, FinSystem.step_eq_app_unit]
  refine ⟨M.gen (fn92 Q F), F', ⟨r.mass, (FinSystem.isometry4 _ (pred5 Unit)).injective ?_, fun s hs => ?_⟩,
    fun ι _ => ?_⟩
  · rw [hF' _ hQ.zero, r.zero, FinSystem.zero_eq_zero29]
  · rw [← r.deg s hs, finiteEq_eq_gt, finiteEq_eq_gt, ← NSEqGtElim.eq_gt_unit_eq2 pred5]
    simp only [fun i => hF' _ (hs.1 i)]
  · rw [← FinSystem.gen_exists_appEq_app]
    congr 1
    ext U
    exact ⟨fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, e ▸ step x a hx⟩,
      fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, pred5.injective2 (e.trans (step x a hx).symm)⟩⟩
theorem app_eq7 (gen : ∀ (ι : Type) [Fintype ι], M.exists2 (fn92 Q F) ι = Set.univ) :
    ∃ a : LatticeSystem.SysAction (RenamingGroup N) M.toLatticeSystem,
      (∀ g ι [Fintype ι] (S : M.Sub ι), FinSystem.dimOf (M := M) ((a.hom g).app ι S) = FinSystem.dimOf S) ∧
      ∀ (g : RenamingGroup N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (RenamingGroup N) ({x // Q x} × ℝ) :=
    { smul g p := (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have range : Set.range (oneStepCoreLib2 Q F) = fn92 Q F :=
    Set.ext fun U => ⟨fun ⟨p, e⟩ => ⟨_, _, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨a, ha⟩ := M.app_eq7 (G := RenamingGroup N) (oneStepCoreLib2 Q F) (range ▸ gen) fun g _ _ _ _ c t => by
    rw [← FinSystem.sub_eq_iSup_along, ← FinSystem.sub_eq_iSup_along]
    exact (r.dimOf_eq_gt_elim hQ h Subtype.val (fun x : {x // Q x} => x.1.move g.1) Subtype.property
      (fun x => hQ.move x.2 g.2) (a₀ := ⟨_, hQ.zero⟩) rfl (fun x hx => by rw [hx, VarPath.move_eq])
      (fun v c β fn94 => h.field133.move ⟨v, fun i => (c i).1, β⟩ g.1 ⟨fun i => (c i).2, fn94⟩ g.2) t c).symm
  exact ⟨a.toSysAction, a.dimOf, fun g x b hx => ha g (⟨x, hx⟩, b)⟩
end Struct41

end CoreLib
