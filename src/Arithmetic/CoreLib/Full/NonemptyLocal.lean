module

public import Arithmetic.CoreLib.Full.EqMassEq
public import Arithmetic.CoreLib.Full.FinsetVarIsTame
public import Arithmetic.CoreLib.InclOfFintypeSub.InclOfFintypeSub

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

structure Local2 (ℓ : ℕ) where
  R : Closed2VarPathImp VarPath.IsTame (Z.Δ ℓ)
  act : R.T.SysAction (RenamingGroup CoordIdx)
  renamingGroupCoordIdxIsTame : ∀ (g : RenamingGroup CoordIdx) x, x.IsTame → act.app g (R.U x) = R.U (x.move g.1)
  inclOf2 : InclOfFintypeSub Z.M R.T
  isTameImpInclOf : ∀ x b, x.IsTame → inclOf2.inclOf ((Z.F x).step b) = R.fn201 x b

theorem range_oneStep_isTame_eq : Set.range (oneStepCoreLib2 VarPath.IsTame Z.F) = fn92 VarPath.IsTame Z.F := by
  ext U
  exact ⟨fun ⟨p, h⟩ => ⟨p.1.1, p.2, p.1.2, h.symm⟩, fun ⟨x, a, hx, h⟩ => ⟨(⟨x, hx⟩, a), h.symm⟩⟩

theorem nonempty_local2 {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.Local2 ℓ) := by
  have hf := Z.model.fintypeDecidable47 hℓ
  obtain ⟨R⟩ := nonempty_closedVar plusImp_isTame_varPath_imp Z.model hf
  obtain ⟨a, ha⟩ := R.app_eq7 plusImp_isTame_varPath_imp hf.field133
  have hp := Z.finsetVar_isTame hℓ R
  obtain ⟨b, hb⟩ := inclOf_eq2 Z.M Z.rep.mass R.T (oneStepCoreLib2 VarPath.IsTame Z.F) (fun p => R.fn201 p.1.1 p.2)
    (fun ι _ => by rw [Z.range_oneStep_isTame_eq]; exact Z.gen ι)
    (fun p => (R.memAnd4 plusImp_isTame_varPath_imp hf.field133 hp p.1.2 p.2).1)
    ⟨(⟨_, plusImp_isTame_varPath_imp.zero⟩, 0), by
      change (Z.F VarPath.trivObj).step 0 = ⊤
      rw [Z.rep.zero]
      exact if_pos le_rfl, (R.trivObj_eq_le_zero plusImp_isTame_varPath_imp hf.field133 hp 0).trans (if_pos le_rfl)⟩
    fun v a => Z.eq_gt_eq_dimOf hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) fun i => (a i).1.2
  exact ⟨⟨R, a, ha, b, fun x β hx => hb (⟨x, hx⟩, β)⟩⟩

namespace Local2
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)
include hℓ
theorem fintypeDecidable49 : D.R.T.FintypeDecidableEqMem ℓ := D.R.fintypeDecidable49 hℓ plusImp_isTame_varPath_imp Z.model
theorem app_inclOf_eq_inclOf_app (g : RenamingGroup CoordIdx) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.inclOf2.inclOf S) = D.inclOf2.inclOf ((Z.eqMassEq.act.hom g).app ι S) := by
  refine D.inclOf2.app_inclOf_eq_inclOf_app Z.rep.mass Z.eqMassEq.act Z.eqMassEq.fintypeSubDimOf D.act Z.gen ?_ g S
  rintro g _ ⟨x, b, hx, rfl⟩
  have e : (Z.eqMassEq.act.hom g).app Unit ((Z.F x).step b) = (Z.F (x.move g.1)).step b :=
    Z.eqMassEq.aux68 g x b hx
  refine Eq.trans ?_ (congrArg D.inclOf2.inclOf e).symm
  rw [D.isTameImpInclOf x b hx, D.isTameImpInclOf _ b (hx.move g.2)]
  exact D.R.app_eq_move_one plusImp_isTame_varPath_imp (Z.model.fintypeDecidable47 hℓ).field133 (Z.finsetVar_isTame hℓ D.R) D.act D.renamingGroupCoordIdxIsTame g hx b
end Local2
end Full

end CoreLib
