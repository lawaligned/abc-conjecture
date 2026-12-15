import Arithmetic.ExplicitBounds.CountingFieldsBounds.ElimEqGtRenameOne
import Arithmetic.ExplicitBounds.CountingFieldsBounds.ImpFieldNumberImpFieldNumberImp

section

namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 _root_.AbcStatement2 Arithmetic2.Variants2.ExplicitInequalities2.Torsion2 CountingFieldsBounds2.NSFieldNumberField2

def fiveExponentialsConstant2 (d g : ℕ) : ℕ := tower2 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

def CountsFiveExponentials2 : Prop := UnramifiedOutsideWith2 fiveExponentialsConstant2 ∧
  DiscriminantMultiplicityWith2 fiveExponentialsConstant2 ∧ NearlyLinearWith2 fiveExponentialsConstant2 ∧ MalleUpperWith2 fiveExponentialsConstant2 ∧
      ClassGroupTorsionWith2 fun d l g => fiveExponentialsConstant2 ((d + 1) * l) g

def tower2PowMul (n c g : ℕ) : ℕ := tower2 4 (10 ^ 7 * (2 ^ (n + 4) ^ 4 * (c + g + 1)) ^ 6)

def FinAddImpLeImpImpFinAdd : Prop :=
  FinAddOne4 → LeImpExistsFintypeImp → FinAddOneImpFin → FintypeImpMvPolynomialFinsetImp →
      NSFieldNumberField2.FinAddOne2 tower2PowMul

def PowAddPowMulMulAdd : Prop := (∀ d g, powAddOne (NSFieldNumberField2.powMulPowSubOne NSFieldNumberField2.mulAddOneAddOne
    tower2PowMul) d g ≤
  fiveExponentialsConstant2 d g) ∧ ∀ d l g, powMulSum fiveExponentialsConstant2 d l g ≤ fiveExponentialsConstant2 ((d + 1) * l) g

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
