module

public import Arithmetic.CoreLib.ModP.NrmStarOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSDistUnitAux
open MetricCone Convexity

variable {K : Type} [Field K] {M N : FinSystem.{0} K}

section Hom
variable {Γ : Type} [Group Γ] {a : SysAction Γ M} {b : SysAction Γ N} (i : HomTov747052DimOf a b)
theorem isometry_unit : Isometry i.unit2 := isometry5 _ _
theorem dist_unit_eq_dist2 (x y : M.F) : dist (i.unit2 x) (i.unit2 y) = dist x y := (isometry_unit i).dist_eq x y
theorem inner__unit_eq_inner_4 (x y : M.F) : inner_ (i.unit2 x) (i.unit2 y) = inner_ x y := inner__eq_inner_15 _ _ x y
theorem nrm_unit_eq_nrm2 (x : M.F) : nrm (i.unit2 x) = nrm x := nrm_eq_nrm16 _ _ x
theorem unit_eq_unit10 (x y : M.F) : i.unit2 (x ⊞₂ y) = i.unit2 x ⊞₂ i.unit2 y := eq551 _ _ x y
theorem unit_smul_eq_smul (t : ℝ≥0) (x : M.F) : i.unit2 (t • x) = t • i.unit2 x := smul_eq_smul42 _ _ t x
theorem unit_average_eq_average3 (x : M.F) : (i.unit2 x).average = x.average := average_eq_average4 _ _ x
theorem unit_aux_eq_unit (A : ℝ≥0) (x : M.F) : i.unit2 (x.aux11 A) = (i.unit2 x).aux11 A := aux_eq_aux13 _ _ A x
theorem pred_unit_iff_pred {x y z : M.F} : RFiltration.Pred64 (i.unit2 x) (i.unit2 y) (i.unit2 z) ↔ RFiltration.Pred64 x y z := pred82 _ _
theorem dist_unit_aux_eq (A : ℝ≥0) (x : M.F) : dist (i.unit2 x) ((i.unit2 x).aux11 A) = dist x (x.aux11 A) := by
  rw [← unit_aux_eq_unit, dist_unit_eq_dist2]
end Hom

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
theorem eq_gt_eq13 (i : HomTov747052DimOf a b) (z : OnePoint (ZMod p) → M.F) : fn233 (fun s => i.unit2 (z s)) = fn233 z := eq_gt_eq9 _ _ z
theorem fieldEq_eq_unit_fieldEq (i : HomTov747052DimOf a b) (X : VecImpCovec a) : (X.fn266 i).fieldEqGt = i.unit2 X.fieldEqGt :=
  frobLimit_eq_gt_eq2 p _ _ _ i.hom (i.dimOf Unit)
theorem eq529 (i : HomTov747052DimOf a b) (X : VecImpCovec a) : (X.fn266 i).fn109 = X.fn109 := by
  rw [VecImpCovec.fn109, fieldEq_eq_unit_fieldEq, nrm_unit_eq_nrm2, VecImpCovec.fn109]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem eq_unit (i : HomTov747052DimOf a b) (X : VecImpCovec a) : (X.fn266 i).V' = i.unit2 X.V' := (unit_eq_unit10 i _ _).symm

end CoreLib.ModP.NSDistUnitAux
