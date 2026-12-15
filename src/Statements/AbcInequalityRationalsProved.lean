import Statements.AbcInequalityRationals
import Arithmetic.Assembly.Main

set_option smartUnfolding false in
theorem AbcInequalityRationalsProved.definitions_agree :
    @AbcInequalityRationals.AbcStatement.naturalRadical = @_root_.AbcStatement2.naturalRadical2 ∧
    @AbcInequalityRationals.AbcStatement.NaturalInequalityAt = @_root_.AbcStatement2.NaturalInequalityAt2 ∧
    @AbcInequalityRationals.AbcStatement.tower = @_root_.AbcStatement2.tower2 ∧
    @AbcInequalityRationals.AbcStatement.AbcInequality = @_root_.AbcStatement2.AbcInequality2 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem AbcInequalityRationalsProved.statement_eq :
    AbcInequalityRationals.Statement = (type_of% Arithmetic2.abcInequality) :=
  rfl

theorem AbcInequalityRationalsProved.statement_holds : AbcInequalityRationals.Statement :=
  Arithmetic2.abcInequality
