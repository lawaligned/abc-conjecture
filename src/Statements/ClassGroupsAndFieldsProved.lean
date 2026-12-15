import Statements.ClassGroupsAndFields
import Arithmetic.ExplicitBounds.CountingFieldsBounds.CountsFiveExponentials

set_option smartUnfolding false in
theorem ClassGroupsAndFieldsProved.definitions_agree :
    @ClassGroupsAndFields.AbcStatement.tower = @_root_.AbcStatement2.tower2 ∧
    @ClassGroupsAndFields.CountingFields.Subfields = @_root_.CountingFields2.Subfields2 ∧
    @ClassGroupsAndFields.CountingFields.AtMost = @_root_.CountingFields2.AtMost2 ∧
    @ClassGroupsAndFields.CountingFields.index = @_root_.CountingFields2.index ∧
    @ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith = @_root_.CountingFields2.UnramifiedOutsideWith2 ∧
    @ClassGroupsAndFields.CountingFields.DiscriminantMultiplicityWith = @_root_.CountingFields2.DiscriminantMultiplicityWith2 ∧
    @ClassGroupsAndFields.CountingFields.NearlyLinearWith = @_root_.CountingFields2.NearlyLinearWith2 ∧
    @ClassGroupsAndFields.CountingFields.MalleUpperWith = @_root_.CountingFields2.MalleUpperWith2 ∧
    @ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith = @_root_.CountingFields2.ClassGroupTorsionWith2 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith = @_root_.Arithmetic2.Variants2.ExplicitInequalities2.Torsion2.UnramifiedOutsideWith2 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith = @_root_.Arithmetic2.Variants2.ExplicitInequalities2.Torsion2.DiscriminantMultiplicityWith2 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith = @_root_.Arithmetic2.Variants2.ExplicitInequalities2.Torsion2.NearlyLinearWith2 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith = @_root_.Arithmetic2.Variants2.ExplicitInequalities2.Torsion2.MalleUpperWith2 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith = @_root_.Arithmetic2.Variants2.ExplicitInequalities2.Torsion2.ClassGroupTorsionWith2 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant = @_root_.ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.fiveExponentialsConstant2 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials = @_root_.ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.CountsFiveExponentials2 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.AllCountsWith = @_root_.ExplicitBounds2.CountingFieldsBounds2.AllCountsWith2 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst = @_root_.ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.towerConst2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem ClassGroupsAndFieldsProved.statement_eq :
    ClassGroupsAndFields.Statement = ((type_of% @ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.countsFiveExponentials2) ∧ (type_of% @ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.allCountsWith2_towerConst2_2)) :=
  rfl

set_option smartUnfolding false in
theorem ClassGroupsAndFieldsProved.statement_holds : ClassGroupsAndFields.Statement :=
  ClassGroupsAndFieldsProved.statement_eq.mpr ⟨ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.countsFiveExponentials2, ExplicitBounds2.CountingFieldsBounds2.TowerConstants2.allCountsWith2_towerConst2_2⟩
