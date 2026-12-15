module

public import Arithmetic.CoreLib.FintypeDecidableEqFintypeImpImpCoordIdx
public import Arithmetic.CoreLib.FieldSystem.FieldSystem
import Arithmetic.CoreLib.NrmPowEqPowAndInnerEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

namespace Full
variable (Z : Full)

theorem eq26 : FinsetVarPathImp VarPath.IsTame Z.F := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨left, prod, right⟩ := RFiltration.nrm_pow_eq_pow_and_inner__eq (L := Z.M.Sub Unit) h
  have norm : ∀ {y : VarPath CoordIdx}, y.Tame I → nrm (Z.F y) ^ 2 = VarPath.innerOn I y y := fun hy => by
    rw [(Z.rep.average_eq2 plusImp_isTame_varPath_imp Z.model ⟨I, hy⟩).2, hy.norm_pow_eq_innerOn]
  rw [inner_, Z.rep.dist_eq_distOn plusImp_isTame_varPath_imp Z.model hx hx' hc, VarPath.distOn_pow_eq_innerOn hc.1 hc.2.1, norm hc.1,
    norm hc.2.1] at prod
  rw [h]
  exact gaussianReal_eq_gaussianReal2 (by rw [← left, norm hc.1, hp]) (by linarith) (by rw [← right, norm hc.2.1, hr]) a b
theorem power2 {m : ℕ} (c : FinImpFinset m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → VarPath CoordIdx) (a : κ → ℝ) (h : ∀ i j, (x i j).Tame (c.I j)) :
    FinSystem.dimOf (M := Z.M) (⨆ i, LatticeSystem.Sub.along (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      FinSystem.dimOf (M := Z.M) (⨆ i, LatticeSystem.Sub.along (fun r => v r i)
        ((Z.F (VarPath.foldrAddTrivObj (List.ofFn (x i)))).step (a i))) := by
  let X : Option κ → Fin m → VarPath CoordIdx := fun o => o.elim (fun _ => .trivObj) x
  have on : ∀ o j, (X o j).Tame (c.I j) := fun o j => by
    cases o
    exacts [VarPath.trivObj_varPath_tame, h _ j]
  rw [← FinSystem.sub_eq_iSup_along, ← FinSystem.sub_eq_iSup_along]
  refine Z.rep.dimOf_eq_gt_step plusImp_isTame_varPath_imp Z.model (fun o => VarPath.foldrAddTrivObj (List.ofFn (X o)))
    (fun o => c.pow (X o)) (fun o => (c.pow_isTame_and_foldrAdd (on o)).2) (fun o => (c.pow_isTame_and_foldrAdd (on o)).1)
    ⟨none, c.pow_eq_gt_trivObj.2, c.pow_eq_gt_trivObj.1⟩ (fun o => ?_)
    (fun w s β hw => Z.finImp2 c w (fun i => X (s i)) β hw fun i => on (s i)) v some a
  rw [← (c.pow_isTame_and_foldrAdd (on o)).2.norm_eq_zero_iff_eq_trivObj, ← (c.pow_isTame_and_foldrAdd (on o)).1.norm_eq_zero_iff_eq_trivObj, c.pow_norm_eq_foldrAdd (on o)]

def eqMassEq : FieldSystem ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.app_eq7 plusImp_isTame_varPath_imp Z.model Z.gen).choose
  fintypeSubDimOf := (Z.rep.app_eq7 plusImp_isTame_varPath_imp Z.model Z.gen).choose_spec.1
  aux68 g x a h := (Z.rep.app_eq7 plusImp_isTame_varPath_imp Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.eq26
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.rescaleBy_eq_smul plusImp_isTame_varPath_imp Z.model hx hξ
  add := Z.add
  lift := Z.lift
  aux67 := Z.aux67
  power := Z.power2

end Full

end CoreLib
