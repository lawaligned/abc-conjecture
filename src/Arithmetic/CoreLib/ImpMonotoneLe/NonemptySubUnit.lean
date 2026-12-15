module

public import Arithmetic.CoreLib.ImpMonotoneLe.NonemptyZeroImp
import Arithmetic.CoreLib.ImpMonotoneLe.EqZeroEqOneSubIsom

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

namespace ImpMonotoneLe
variable {T : Type} [Preorder T] (τ : ImpMonotoneLe T)

theorem ZeroImpSub.nonempty_subUnit {τ : ImpMonotoneLe T} (R : τ.ZeroImpSub) : Nonempty τ.SubUnitZeroStruct := by
  have hO : ∀ φ, R.eqZeroEqOneSubIsom.tow961244EqFin.shiftSubOne φ Unit = R.Alg φ := fun φ => (R.shiftSub_eq_pow φ Unit).trans (LatticeSystem.Sub.pow_unit_eq2 _)
  have hU : (fun p : T × ℝ => R.U p.1 ⊔ R.eqZeroEqOneSubIsom.tow961244EqFin.shiftSubOne p.2 Unit) = R.eqZeroEqOneSubIsom.U :=
    funext fun p => congrArg (R.U p.1 ⊔ ·) (hO p.2)
  refine ⟨⟨R.eqZeroEqOneSubIsom.tow961244EqFin, R.struct2, R.U, R.mono, fun φ => (hO φ).symm, hU ▸ R.eqZeroEqOneSubIsom.gen, fun ϑ φ l => ?_,
    fun φ ρ κ _ _ v l => ?_⟩⟩
  · simp only [hO]
    exact R.eqZeroEqOneSubIsom.shift_unit_one_eq ϑ (l, φ) _
  · rw [R.shiftSub_eq_pow]
    exact R.eq_gt_alg_pow φ v l
theorem nonempty_subUnit : Nonempty τ.SubUnitZeroStruct := τ.nonempty_zeroImp2.elim ZeroImpSub.nonempty_subUnit
end ImpMonotoneLe

end CoreLib
