module

public import Arithmetic.CoreLib.FintypeDecidableEqFintypeImpImpCoordIdx
import Arithmetic.CoreLib.GaussianRealRealIciEq

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

namespace RFiltration
variable {L : Type*} [ValLattice L]

theorem isProbabilityMeasure_joint (hm : totalOf L = 1) (x y : RFiltration L) : IsProbabilityMeasure (joint x y) :=
  isProbabilityMeasure_iff_real.2 (by rw [joint_real_univ_eq, hm])

theorem joint_smul_eq_joint {t : ℝ≥0} (ht : t ≠ 0) (x y : RFiltration L) :
    joint (t • x) (t • y) = (joint x y).map fun z => (t : ℝ) • z :=
  joint_eq _ _ fun a b => by
    have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), smul_step_step ht, smul_step_step ht,
      ← joint_real_ici_eq_step]
    congr 1
    ext z
    simp only [mem_preimage, mem_prod, mem_Ici, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_le_iff₀' pos]

theorem joint_zero_rFiltration_zero (hm : totalOf L = 1) : joint (0 : RFiltration L) 0 = Measure.dirac 0 :=
  joint_eq _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), zero_rFiltration_step_zero, zero_rFiltration_step_zero]
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;>
      simp [indicator, ha, hb, ValLattice.val_bot, Prod.le_def, ← hm, totalOf]
end RFiltration

namespace CoordIdxImpCoordIdx
variable (P : CoordIdxImpCoordIdx) {I : Finset CoordIdx} {x x' : VarPath CoordIdx}

instance (x x' : VarPath CoordIdx) : IsProbabilityMeasure (RFiltration.joint (P.F x) (P.F x')) :=
  RFiltration.isProbabilityMeasure_joint (L := P.M.Sub Unit) P.rep.mass _ _

theorem joint_move_one_move (hx : x.IsTame) (hx' : x'.IsTame) (g : RenamingGroup CoordIdx) :
    RFiltration.joint (P.F (x.move g.1)) (P.F (x'.move g.1)) = RFiltration.joint (P.F x) (P.F x') := by
  obtain ⟨act, dimOf, step⟩ := P.rep.app_eq7 plusImp_isTame_varPath_imp P.model P.gen
  refine RFiltration.joint_eq _ _ fun a b => ?_
  rw [RFiltration.joint_real_ici_eq_step, ← step g x a hx, ← step g x' b hx']
  exact (dimOf g Unit _).symm.trans (congrArg FinSystem.dimOf ((act.hom g).app_eq_app _ _))

theorem joint_rescaleBy_eq_joint (hx : x.Tame I) (hx' : x'.Tame I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    RFiltration.joint (P.F ((x.fn175 c).rescaleBy w)) (P.F ((x'.fn175 c).rescaleBy w)) =
      (RFiltration.joint (P.F x) (P.F x')).map fun z => w • z := by
  lift w to ℝ≥0 using hw.le
  have ne : w ≠ 0 := (NNReal.coe_pos.1 hw).ne'
  obtain ⟨g, -, -, hg⟩ := eq_move_one c I
  rw [P.rep.rescaleBy_eq_smul plusImp_isTame_varPath_imp P.model ⟨_, hx.fn175 c⟩ ne, P.rep.rescaleBy_eq_smul plusImp_isTame_varPath_imp P.model ⟨_, hx'.fn175 c⟩ ne,
    RFiltration.joint_smul_eq_joint ne, hg x hx, hg x' hx', P.joint_move_one_move ⟨I, hx⟩ ⟨I, hx'⟩]

theorem joint_add_eq_joint {I' : Finset CoordIdx} {y y' : VarPath CoordIdx} (hx : x.Tame I) (hx' : x'.Tame I) (hy : y.Tame I')
    (hy' : y'.Tame I') (hd : Disjoint I I') : RFiltration.joint (P.F (x.add y)) (P.F (x'.add y')) =
      ((RFiltration.joint (P.F x) (P.F x')).prod (RFiltration.joint (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have step : ∀ {A : Finset CoordIdx} {z : VarPath CoordIdx}, z.Tame A → ∀ a,
      LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame P.F A) Unit ((P.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add _ _ _ _ hx hy hd, P.add _ _ _ _ hx' hy' hd]
  exact FinSystem.Indep.joint_eq_joint_joint_map_eq (P.prod.aux451 hd) (LatticeSystem.closed2_eq_gt_abs _) (LatticeSystem.closed2_eq_gt_abs _) P.rep.mass (step hx) (step hy)
    (step hx') (step hy')

theorem joint_aux_eq_joint_eq_gt (hx : x.Tame I) (hx' : x'.Tame I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    RFiltration.joint (P.F (VarPath.aux16 s fun k => (x.fn175 (c k)).rescaleBy (w k)))
        (P.F (VarPath.aux16 s fun k => (x'.fn175 (c k)).rescaleBy (w k))) =
      (Measure.pi fun _ : J => RFiltration.joint (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have field101 : ∀ {k k'}, k ≠ k' → Disjoint (I.image (CoordIdx.eqEq (c k))) (I.image (CoordIdx.eqEq (c k'))) := fun ne => by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
    exact ne (hc (CoordIdx.eq_and_eq6 e).1).symm
  have on : ∀ {z : VarPath CoordIdx}, z.Tame I → ∀ s : Finset J, (VarPath.aux16 s fun k => (z.fn175 (c k)).rescaleBy (w k)).Tame
      (s.biUnion fun k => I.image (CoordIdx.eqEq (c k))) := fun hz s =>
    VarPath.aux_tame_biUnion s _ _ (fun k _ => (hz.fn175 _).rescaleBy (hw k)) fun _ _ _ _ ne => field101 ne
  induction s using Finset.induction_on with
  | empty =>
    rw [VarPath.aux_empty_eq_trivObj, VarPath.aux_empty_eq_trivObj, P.rep.zero,
      RFiltration.joint_zero_rFiltration_zero (L := P.M.Sub Unit) P.rep.mass]
    simp
  | insert k s hk ih =>
    rw [VarPath.aux_insert_eq_add, VarPath.aux_insert_eq_add, eq_gt_map_eq _ w hk, ← ih, ← P.joint_rescaleBy_eq_joint hx hx' (c k) (hw k)]
    exact P.joint_add_eq_joint ((hx.fn175 _).rescaleBy (hw k)) ((hx'.fn175 _).rescaleBy (hw k)) (on hx s) (on hx' s)
      ((Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => field101 fun e => hk (e ▸ hk'))
end CoordIdxImpCoordIdx

theorem FinsetImpPos.eqEq_eq_aux_univ (W : FinsetImpPos) (x : VarPath CoordIdx) :
    W.eqEq17 x = VarPath.aux16 Finset.univ fun c : W.s => (x.fn175 c).rescaleBy (W.w c) := by
  funext t
  simp only [FinsetImpPos.eqEq17, VarPath.aux16, Finset.univ_eq_attach]
  rw [Finset.sup_attach W.s fun c => (x.fn175 c).rescaleBy (W.w c) t,
    Finset.inf_attach W.s fun c => (x.fn175 c).rescaleBy (W.w c) t]

end CoreLib
