import Statements.EffectiveSubspace
import Arithmetic.ExplicitBounds.SubspaceTheorem.ExistsHyperplaneOfSingleBound

theorem EffectiveSubspaceProved.definitions_agree :
    @EffectiveSubspace.Arithmetic.Roth.Subspace.infiniteNorm = @_root_.Arithmetic2.Roth2.Subspace2.infiniteNorm2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.finiteNorm = @_root_.Arithmetic2.Roth2.Subspace2.finiteNorm2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight = @_root_.Arithmetic2.Roth2.Subspace2.relativeLogHeight2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight = @_root_.Arithmetic2.Roth2.Subspace2.affineHeight2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.formHeight = @_root_.Arithmetic2.Roth2.Subspace2.formHeight2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.listHeight = @_root_.Arithmetic2.Roth2.Subspace2.listHeight2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.leftHandSide = @_root_.Arithmetic2.Roth2.Subspace2.lhs ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.Frames = @_root_.Arithmetic2.Roth2.Subspace2.Frames2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound = @_root_.Arithmetic2.Roth2.Subspace2.singleBound2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EffectiveSubspaceProved.statement_eq :
    EffectiveSubspace.Statement = (type_of% @ExplicitBounds2.SubspaceTheorem2.exists_hyperplane_of_singleBound2) :=
  rfl

theorem EffectiveSubspaceProved.statement_holds : EffectiveSubspace.Statement :=
  @ExplicitBounds2.SubspaceTheorem2.exists_hyperplane_of_singleBound2
