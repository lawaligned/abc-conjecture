module

public import Arithmetic.CoreLib.ISupAlongEq
public import Arithmetic.CoreLib.VarPath.NormPowEqInnerOnImports
public import Arithmetic.CoreLib.FinSystem.Closed2EqGtAbs
public import Arithmetic.CoreLib.EqGtLeAddCardMulAverageImports
public import Arithmetic.CoreLib.FixedPointsOmitMetricSpace
import Arithmetic.CoreLib.FinSystemZeroMass.InnerEqInnerOnAnd
import Arithmetic.CoreLib.NSDisjointAndMove.DisjointAndRenamingOne
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

structure FieldSystem (K : Type) [Field K] where
  M : FinSystem.{0} K
  mass : M.totalOf = 1
  F : VarPath CoordIdx → M.F
  act : LatticeSystem.SysAction (RenamingGroup CoordIdx) M.toLatticeSystem
  fintypeSubDimOf : ∀ g ι [Fintype ι] (S : M.Sub ι), FinSystem.dimOf (M := M) ((act.hom g).app ι S) = FinSystem.dimOf S
  aux68 : ∀ (g : RenamingGroup CoordIdx) (x : VarPath CoordIdx) a, x.IsTame → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : FinsetVarPathImp VarPath.IsTame F
  normal : ∀ x x' : VarPath CoordIdx, x.IsTame → x'.IsTame → ∃ p q r, ∀ a b,
    FinSystem.dimOf (M := M) ((F x).step a ⊓ (F x').step b) = gaussianRealZeroOne p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : VarPath CoordIdx), ξ ≠ 0 → x.IsTame → F (x.rescaleBy ξ) = ξ • F x
  add : ∀ I I' (x x' : VarPath CoordIdx), x.Tame I → x'.Tame I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : VarPath CoordIdx), x.Tame I → F (x.lift ϱ I) = (ϱ • F (VarPath.F (ofCoords I))) ⊞₂ F x
  aux67 : ∀ (ϱ : ℝ≥0) I (x x' : VarPath CoordIdx), x.Tame I → x'.Tame I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : FinImpFinset m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → VarPath CoordIdx) (a : κ → ℝ), (∀ i j, (x i j).Tame (c.I j)) →
    FinSystem.dimOf (M := M) (⨆ i, LatticeSystem.Sub.along (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      FinSystem.dimOf (M := M) (⨆ i, LatticeSystem.Sub.along (fun r => v r i)
        ((F (VarPath.foldrAddTrivObj (List.ofFn (x i)))).step (a i)))

namespace FieldSystem
variable {K : Type} [Field K] (A : FieldSystem K)
def eqEq9 (g : RenamingGroup CoordIdx) (y : A.M.F) : A.M.F := FinSystem.fn101 (A.act.hom g) (A.fintypeSubDimOf g Unit) y
theorem eqEq_step_eq_app (g : RenamingGroup CoordIdx) (y : A.M.F) (a : ℝ) : (A.eqEq9 g y).step a = (A.act.hom g).app Unit (y.step a) := rfl
theorem eqEq_one_eq (y : A.M.F) : A.eqEq9 1 y = y := RFiltration.ext (funext fun _ => A.act.one Unit _)
theorem eqEq_mul_eq_eqEq (g h : RenamingGroup CoordIdx) (y : A.M.F) : A.eqEq9 (g * h) y = A.eqEq9 g (A.eqEq9 h y) :=
  RFiltration.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (RenamingGroup CoordIdx) A.M.F where
  smul := A.eqEq9
  one_smul := A.eqEq_one_eq
  mul_smul := A.eqEq_mul_eq_eqEq
theorem smul_eq11 (g : RenamingGroup CoordIdx) (y : A.M.F) : g • y = A.eqEq9 g y := rfl
theorem isometry_eqEq (g : RenamingGroup CoordIdx) : Isometry (A.eqEq9 g) := FinSystem.isometry4 _ _
instance : IsIsometricSMul (RenamingGroup CoordIdx) A.M.F := ⟨A.isometry_eqEq⟩
theorem eqEq_eq_move_one (g : RenamingGroup CoordIdx) {x : VarPath CoordIdx} (h : x.IsTame) : A.eqEq9 g (A.F x) = A.F (x.move g.1) :=
  RFiltration.ext (funext fun a => A.aux68 g x a h)
theorem aux485 (g : RenamingGroup CoordIdx) : A.eqEq9 g 0 = 0 := FinSystem.zero_eq_zero29 _ _
theorem eqEq_eq_eqEq11 (g : RenamingGroup CoordIdx) (y z : A.M.F) : A.eqEq9 g (y ⊞₂ z) = A.eqEq9 g y ⊞₂ A.eqEq9 g z :=
  FinSystem.eq551 _ _ y z
theorem eqEq_smul_eq_smul (g : RenamingGroup CoordIdx) (ξ : ℝ≥0) (y : A.M.F) : A.eqEq9 g (ξ • y) = ξ • A.eqEq9 g y :=
  FinSystem.smul_eq_smul42 _ _ ξ y
theorem eqEq_aux_eq_eqEq_aux (g : RenamingGroup CoordIdx) (y : A.M.F) (c : ℝ) : A.eqEq9 g (y.aux30 c) = (A.eqEq9 g y).aux30 c := rfl
theorem eqEq_average_eq_average (g : RenamingGroup CoordIdx) (y : A.M.F) : (A.eqEq9 g y).average = y.average := by
  rw [RFiltration.average, eqEq9, FinSystem.lawOn_eq_lawOn7, RFiltration.average]
theorem inner__eqEq_eq_inner_ (g : RenamingGroup CoordIdx) (y z : A.M.F) : inner_ (A.eqEq9 g y) (A.eqEq9 g z) = inner_ y z := FinSystem.inner__eq_inner_14 _ _ y z
def fn143 : Set (A.M.Sub Unit) := {U | ∃ x a, VarPath.IsTame x ∧ U = (A.F x).step a}
def Struct70 {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := LatticeSystem.Struct70 A.fn143 ι S
theorem zero_eq_zero : A.F VarPath.trivObj = 0 := (FinsetVarPathImp.inner__eq_innerOn_and A.mass plusImp_isTame_varPath_imp A.chain).1
theorem top_mem2 : ⊤ ∈ A.fn143 :=
  ⟨.trivObj, 0, plusImp_isTame_varPath_imp.zero, by rw [A.zero_eq_zero, RFiltration.zero_rFiltration_step_zero, ite_eq_left le_rfl]⟩
theorem bot_mem2 : ⊥ ∈ A.fn143 :=
  ⟨.trivObj, 1, plusImp_isTame_varPath_imp.zero, by rw [A.zero_eq_zero, RFiltration.zero_rFiltration_step_zero, ite_eq_right one_pos.not_ge]⟩
theorem Struct70.actOn {A : FieldSystem K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.Struct70 S) (g : RenamingGroup CoordIdx) :
    A.Struct70 ((A.act.hom g).app ι S) :=
  (A.act.hom g).fn212 (𝒰 := A.fn143) (𝒱 := A.fn143)
    (fun _ ⟨x, a, hx, e⟩ => .gen ⟨_, a, hx.move g.2, e ▸ A.aux68 g x a hx⟩) h
theorem average_eq_zero_eq {x : VarPath CoordIdx} (h : x.IsTame) : (A.F x).average = 0 ∧ nrm (A.F x) = x.norm :=
  have facts := (FinsetVarPathImp.inner__eq_innerOn_and A.mass plusImp_isTame_varPath_imp A.chain).2.1 x h
  ⟨facts.1, facts.2.1⟩
theorem dimOf_step_eq_gaussianReal_norm {x : VarPath CoordIdx} (h : x.IsTame) (b : ℝ) : FinSystem.dimOf ((A.F x).step b) = gaussianRealZeroOneRealAbs x.norm b :=
  ((FinsetVarPathImp.inner__eq_innerOn_and A.mass plusImp_isTame_varPath_imp A.chain).2.1 x h).2.2.1 b
theorem inner__eq_innerOn {I : Finset CoordIdx} {x x' : VarPath CoordIdx} (h : VarPath.TameAndTame I x x') :
    inner_ (A.F x) (A.F x') = VarPath.innerOn I x x' :=
  ((FinsetVarPathImp.inner__eq_innerOn_and A.mass plusImp_isTame_varPath_imp A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem inner__eq_zero6 {I I' : Finset CoordIdx} {x x' : VarPath CoordIdx} (h : x.Tame I) (h' : x'.Tame I')
    (hd : Disjoint I I') : inner_ (A.F x) (A.F x') = 0 := by
  have sum := nrm_pow_eq_nrm_pow_add_nrm (A.F x) (A.F x')
  rw [← A.add I I' x x' h h' hd, (A.average_eq_zero_eq ⟨_, h.add h' hd⟩).2, (A.average_eq_zero_eq ⟨I, h⟩).2, (A.average_eq_zero_eq ⟨I', h'⟩).2,
    VarPath.add_norm_pow_eq h h' hd] at sum
  linarith
theorem opposite_ofCoords_leSub_top (I : Finset CoordIdx) : RFiltration.Opposite (A.F (VarPath.F (ofCoords I))) (A.F (VarPath.leSubOne ⊤ I)) := by
  have lift := A.lift 1 I _ (VarPath.leSub_tame le_top)
  rw [NNReal.coe_one, VarPath.leSub_top_lift_one, A.zero_eq_zero, one_smul] at lift
  exact lift.symm
theorem pred_ofCoords_leSub_top {I I' : Finset CoordIdx} {x x' : VarPath CoordIdx} (h : x.Tame I) (h' : x'.Tame I')
    (hd : Disjoint I I') : RFiltration.Pred64 (A.F (VarPath.F (ofCoords I))) (A.F (VarPath.leSubOne ⊤ I)) (A.F (x.add x')) := by
  have top : (VarPath.F (ofCoords I)).Tame I := VarPath.tame4 le_rfl
  have top' : (VarPath.leSubOne ⊤ I).Tame I := VarPath.leSub_tame le_top
  have chain := (h.tameAnd_lift_and_tameAnd le_rfl le_rfl).2
  rw [h.lift_zero_eq] at chain
  have par : Struct39 (A.F (VarPath.F (ofCoords I))) (A.F (VarPath.leSubOne ⊤ I)) (A.F x) := by
    rw [Struct39, A.inner__eq_innerOn chain.1, A.inner__eq_innerOn chain.2, VarPath.innerOn_eq_innerOn3 I x (.leSubOne ⊤ I), VarPath.innerOn_leSub_top_eq h,
      VarPath.innerOn_eq_innerOn3 I x, add_neg_cancel]
  have par' : Struct39 (A.F (VarPath.F (ofCoords I))) (A.F (VarPath.leSubOne ⊤ I)) (A.F x') := by
    rw [Struct39, A.inner__eq_zero6 h' top hd.symm, A.inner__eq_zero6 h' top' hd.symm, add_zero]
  rw [(A.opposite_ofCoords_leSub_top I).pred_iff_struct, A.add I I' x x' h h' hd]
  exact par.box (A.opposite_ofCoords_leSub_top I) par'
private theorem nrm_pow_eq_entropy {I : Finset CoordIdx} {Y : VarT CoordIdx} (h : Y.Supported I) : nrm (A.F (VarPath.F Y)) ^ 2 = entropy I Y := by
  rw [(A.average_eq_zero_eq ⟨I, VarPath.tame4 h⟩).2, (VarPath.tame4 h).norm_pow_eq_innerOn, (VarPath.tameAnd_and_innerOn_eq h le_rfl).2]
private theorem dist_pow_eq_entropy {I : Finset CoordIdx} {Y Y' : VarT CoordIdx} (h : Y.Supported I) (le : Y ≤ Y') :
    dist (A.F (VarPath.F Y)) (A.F (VarPath.F Y')) ^ 2 = entropy I Y - entropy I Y' := by
  rw [dist_pow_eq_pow_add, A.nrm_pow_eq_entropy h, A.nrm_pow_eq_entropy (h.trans le), A.inner__eq_innerOn (VarPath.tameAnd_and_innerOn_eq h le).1,
    (VarPath.tameAnd_and_innerOn_eq h le).2]
  ring
private theorem inner__eq_zero28 {I : Finset CoordIdx} {Y Y' : VarT CoordIdx} (h : Y.Supported I) (h' : Y'.Supported I)
    (e : entropy I (Y ⊓ Y') = entropy I Y + entropy I Y') : inner_ (A.F (VarPath.F Y)) (A.F (VarPath.F Y')) = 0 := by
  obtain ⟨g, I', hd, keep, on⟩ := NSDisjointAndMove.disjoint_and_move_one h h' e
  rw [← A.inner__eqEq_eq_inner_ g, A.eqEq_eq_move_one g ⟨I, VarPath.tame4 h⟩, A.eqEq_eq_move_one g ⟨I, VarPath.tame4 h'⟩, VarPath.move_eq2, VarPath.move_eq2, keep,
    A.inner__eq_zero6 (VarPath.tame4 h) (VarPath.tame4 on) hd]
theorem dist_le_sqrt {I : Finset CoordIdx} {Y Y' : VarT CoordIdx} (h : Y.Supported I) (h' : Y'.Supported I) :
    dist (A.F (VarPath.F Y)) (A.F (VarPath.F Y')) ≤
      √(entropy I (Y ⊓ Y') - entropy I Y') + √(entropy I (Y ⊓ Y') - entropy I Y) := by
  rw [← A.dist_pow_eq_entropy (le_inf h h') inf_le_left, ← A.dist_pow_eq_entropy (le_inf h h') inf_le_right,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, add_comm]
  exact dist_triangle_left _ _ _
theorem dist_pow_eq_mul_entropy_sub_entropy {I : Finset CoordIdx} {Y Y' : VarT CoordIdx} (h : Y.Supported I) (h' : Y'.Supported I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ entropy I (Y ⊓ Y') = entropy I Y + entropy I Y') :
    dist (A.F (VarPath.F Y)) (A.F (VarPath.F Y')) ^ 2 = 2 * entropy I (Y ⊓ Y') - entropy I Y - entropy I Y' := by
  rcases hc with le | ge | e
  · rw [A.dist_pow_eq_entropy h le, inf_eq_left.2 le]
    ring
  · rw [dist_comm, A.dist_pow_eq_entropy h' ge, inf_eq_right.2 ge]
    ring
  · rw [dist_pow_eq_pow_add, A.nrm_pow_eq_entropy h, A.nrm_pow_eq_entropy h', A.inner__eq_zero28 h h' e, e]
    ring
private def StructAbsExistsIsTameTheoremMono (I : Finset CoordIdx) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame A.F I) ι S
private theorem StructAbsExistsIsTameTheoremMono.mono {A : FieldSystem K} {I J : Finset CoordIdx} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.StructAbsExistsIsTameTheoremMono I S) (le : I ⊆ J) : A.StructAbsExistsIsTameTheoremMono J S :=
  LatticeSystem.Struct70.mono (𝒰 := absExistsAnd VarPath.IsTame A.F I) (𝒱 := absExistsAnd VarPath.IsTame A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.tame2 le, e⟩) h
private theorem Struct70.aux258 {A : FieldSystem K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.Struct70 S) :
    ∃ I, A.StructAbsExistsIsTameTheoremMono I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, A.StructAbsExistsIsTameTheoremMono I S) → (∃ I, A.StructAbsExistsIsTameTheoremMono I T) →
      ∃ I, A.StructAbsExistsIsTameTheoremMono I S ∧ A.StructAbsExistsIsTameTheoremMono I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
private theorem zero_eq7 (prod : FinsetDisjointImp VarPath.IsTame A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (fn129 : ∀ a, A.Struct70 (y.step a)) (mean : y.average = 0) : ∃ g, dist y (A.eqEq9 g y) ^ 2 = 2 * nrm y ^ 2 := by
  choose! J tendstoAtTop using fun (S : A.M.Sub Unit) (hS : A.Struct70 S) => hS.aux258
  obtain ⟨I', g, hd, -, x2, x3⟩ := NSDisjointAndMove.disjoint_and_renaming_one (fin.toFinset.biUnion J)
  have on : ∀ a, A.StructAbsExistsIsTameTheoremMono (fin.toFinset.biUnion J) (y.step a) := fun a =>
    (tendstoAtTop _ (fn129 a)).mono (Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩))
  have field137 : ∀ a, A.StructAbsExistsIsTameTheoremMono I' ((A.eqEq9 g y).step a) := fun a =>
    (A.act.hom g).fn212 (𝒰 := absExistsAnd VarPath.IsTame A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move x2 x3, e ▸ A.aux68 g x b hx⟩) (on a)
  have zero : ∀ I a, A.StructAbsExistsIsTameTheoremMono I ((0 : A.M.F).step a) := fun I a => by
    rw [RFiltration.zero_rFiltration_step_zero]
    split_ifs
    exacts [LatticeSystem.Struct70.top _, LatticeSystem.Struct70.bot _]
  have field35 := FinSystem.Indep.dist_pow_eq_dist_pow_add_dist (prod.aux451 hd) (LatticeSystem.closed2_eq_gt_abs _) (LatticeSystem.closed2_eq_gt_abs _) A.mass on (zero _)
    (zero _) field137 (mean.trans RFiltration.zero_average_eq_zero.symm)
  rw [zero_eq, zero_eq10, dist_comm 0, ← nrm, ← nrm, ← inner__eq_nrm_pow2 (A.eqEq9 g y), A.inner__eqEq_eq_inner_, inner__eq_nrm_pow2] at field35
  exact ⟨g, field35.trans (two_mul _).symm⟩
theorem average_eq_zero3 (prod : FinsetDisjointImp VarPath.IsTame A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.Struct70 S' ∧ ModularVal.spread S S' < ε)
    (y : A.M.F) (h : ∀ g : RenamingGroup CoordIdx, A.eqEq9 g y = y) : y.average2 = 0 := by
  have mass : CoreLib.totalOf (A.M.Sub Unit) = 1 := A.mass
  have fix : ∀ g, A.eqEq9 g y.average2 = y.average2 := fun g => by rw [RFiltration.average2, A.eqEq_aux_eq_eqEq_aux, h]
  refine nrm_eq_zero_iff.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (zero_le_nrm _))
  obtain ⟨z, imp2, fin, fn129⟩ := Metric.dense_iff.1 (RFiltration.dense_rFiltration_abs_range (𝒟 := {S | LatticeSystem.Struct70 A.fn143 Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) dense) y (ε / 3) (by positivity)
  have distFrobIterInv : dist z.average2 y.average2 ≤ ε / 3 := (RFiltration.dist_average_le_dist_average mass z y).trans (Metric.mem_ball.1 imp2).le
  obtain ⟨g, field35⟩ := A.zero_eq7 prod (y := z.average2) (fin.subset fun _ ⟨_, e⟩ => ⟨_, e⟩)
    (fun _ => fn129 _) (RFiltration.average_eq_zero5 mass z)
  have close : dist z.average2 (A.eqEq9 g z.average2) ≤ 2 * (ε / 3) := by
    have one3 : dist (A.eqEq9 g z.average2) y.average2 = dist z.average2 y.average2 := by rw [← (A.isometry_eqEq g).dist_eq z.average2, fix]
    linarith [dist_triangle_right z.average2 (A.eqEq9 g z.average2) y.average2]
  have small : nrm z.average2 ≤ dist z.average2 (A.eqEq9 g z.average2) :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (nrm z.average2)]) dist_nonneg).2
  have finNrm2 := dist_triangle_left y.average2 0 z.average2
  simp only [nrm] at small ⊢
  linarith
end FieldSystem

end CoreLib
