import Statements.MordellPlaneCurves
import Arithmetic.ExplicitBounds.CurveHeights.MordellHeightMaxLe

theorem MordellPlaneCurvesProved.definitions_agree :
    @MordellPlaneCurves.AbcStatement.absoluteLogHeight = @_root_.AbcStatement2.ht ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.Arithmetic2.PlaneModel2.AlgebraicNumbers2 ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Place = @_root_.Arithmetic2.PlaneModel2.Place2 ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Genus = @_root_.Arithmetic2.PlaneModel2.Genus2 ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight = @_root_.Arithmetic2.PlaneModel2.HasLargeHeight2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem MordellPlaneCurvesProved.statement_eq :
    MordellPlaneCurves.Statement = (type_of% @ExplicitBounds2.CurveHeights2.mordell_height_max_le2) :=
  rfl

theorem MordellPlaneCurvesProved.statement_holds : MordellPlaneCurves.Statement :=
  @ExplicitBounds2.CurveHeights2.mordell_height_max_le2
