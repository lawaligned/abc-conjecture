module

public import Arithmetic.CoreLib.FintypeDecidableEqFintypeImpImpCoordIdx
import Arithmetic.CoreLib.NSAlongEqGt.EqGtAddOmitVariable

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

theorem paired_eq_paired3 {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Closed2VarPathImp VarPath.IsTame (Z.Δ ℓ)) {x x' : VarPath CoordIdx} (hx : x.IsTame)
    (hx' : x'.IsTame) (ϑ : ℝ) : Z.Δ ℓ (ImpImp4.paired x x' ϑ) = Z.J (ImpImp4.paired x x' ϑ) := by
  rcases le_total 0 ϑ with x2 | x2
  · exact NSAlongEqGt.paired_eq_paired2 Z hℓ R hx hx' x2
  · rw [NSAlongEqGt.paired_eq_add_paired (Z.model.struct4.field133 ℓ hℓ) hx hx', NSAlongEqGt.paired_eq_add_paired Z.model.field133 hx hx',
      NSAlongEqGt.paired_eq_paired2 Z hℓ R hx' hx (neg_nonneg.2 x2)]
theorem finsetVar_isTame {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Closed2VarPathImp VarPath.IsTame (Z.Δ ℓ)) : FinsetVarPathImpTameAndImp VarPath.IsTame (Z.Δ ℓ) :=
  fun I x x' ϑ hx hx' hc => (Z.paired_eq_paired3 hℓ R hx hx' ϑ).trans (Z.model.pair I x x' ϑ hx hx' hc)
theorem eq_gt_eq_dimOf {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Closed2VarPathImp VarPath.IsTame (Z.Δ ℓ)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → VarPath CoordIdx) (b : κ → ℝ) (hx : ∀ i, (x i).IsTame) :
    R.T.fn262 (R.T.eq2 (LatticeSystem.Sub.fn46 v fun i => R.fn201 (x i) (b i))) =
      FinSystem.dimOf (iSupAlongEq v fun i => (Z.F (x i)).step (b i)) := by
  simpa only [NSAlongEqGt.eqGtAddOmitVariable, NSAlongEqGt.dimOfEqGt2, zero_add, iSup_eq_castMat] using NSAlongEqGt.eqGt_zero_eq_dimOf Z hℓ R (Z.finsetVar_isTame hℓ R) v hx b

end Full

end CoreLib
