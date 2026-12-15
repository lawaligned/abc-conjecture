import Statements.EffectiveRoth
import Arithmetic.ExplicitBounds.RothTheorem.RothExplicitThreshold

theorem EffectiveRothProved.definitions_agree :
    @EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold = @_root_.ExplicitBounds2.RothTheorem2.rothExplicitThreshold2 :=
  rfl

theorem EffectiveRothProved.statement_eq :
    EffectiveRoth.Statement = (type_of% @ExplicitBounds2.RothTheorem2.rpow_lt_abs_sub_of_rothExplicitThreshold2) :=
  rfl

theorem EffectiveRothProved.statement_holds : EffectiveRoth.Statement :=
  @ExplicitBounds2.RothTheorem2.rpow_lt_abs_sub_of_rothExplicitThreshold2
