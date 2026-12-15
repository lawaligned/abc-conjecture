import Arithmetic.ExplicitBounds.FintypeImp2
import Arithmetic.ExplicitBounds.FintypeDecidable2
import Arithmetic.ExplicitBounds.FintypeFinset
import Arithmetic.ExplicitBounds.FintypeImp
import Arithmetic.ExplicitBounds.FintypeDecidable

noncomputable section
namespace ExplicitBounds2

def FintypeImpAndFintypeImp : Prop :=
  FintypeImpComp ∧ FintypeImpDef ∧ FintypeImpRenamingGroup ∧
  FintypeImpLoc ∧ FintypeImpEq ∧ ImpPrOfEq ∧ FintypeDecidableEqImpDependsOnSet ∧
  FintypeFinsetCoordIdx ∧ FintypeImpFinsetCoordIdxImp ∧ FintypeImpRenamingGroupLocImp ∧ RenamingGroupImpPermuteDef ∧
  FintypeImpFinsetCoordIdxDependsOn ∧ FintypeImpLocImpLoc ∧ LocAndImpZero ∧ FintypeImpOne ∧ FintypeDecidableEqNeZeroImpLoc ∧
  FintypeDecidableEqNeZero ∧ FintypeDecidableEqNeZero6 ∧ FintypeDecidableEqNeZero5 ∧ FintypeDecidableEqFintypeDecidableEqNeZero ∧ FintypeDecidableEqNeZero2 ∧
  FintypeDecidableEqNeZeroImpOmega ∧ FintypeDecidableEqNeZero4 ∧ FintypeImpDefFintypeZEq ∧ FintypeZ''Imp ∧ FintypeDecidableEqNeZero3 ∧ FintypeDecidableEqFintype9 ∧
  FintypeImpLe ∧ FintypeDecidableEqImpNeImp ∧ FintypeImpExists

theorem fintypeImp39 : FintypeImpAndFintypeImp :=
  ⟨fintypeImp25, fintypeImp26, fintypeImp32,
    fintypeImp36, fintypeImp11, impPr, fintypeDecidable15,
    fintypeFinset, fintypeImp35, fintypeImp27,
    renamingGroup, fintypeImp21, fintypeImp37,
    locAnd8, fintypeImp18, fintypeDecidable26,
    fintypeDecidable45, fintypeDecidable31, fintypeDecidable18, fintypeDecidable27,
    fintypeDecidable30, fintypeDecidable32, fintypeDecidable19, fintypeImp15,
    fintypeZ, fintypeDecidable37, fintypeDecidable6, fintypeImp9, fintypeDecidable20,
    fintypeImp31⟩

end ExplicitBounds2
