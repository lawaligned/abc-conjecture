import Arithmetic.Variants.ExplicitInequalities.ImpComputable

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2.NSFieldNumberField2
open Arithmetic2 Arithmetic2.Variants2 Arithmetic2.Variants2.ExplicitInequalities2 Arithmetic2.Variants2.ExplicitInequalities2.Torsion2 CountingFields2

def ImpFieldNumberImpZeroLtImp : Prop :=
  ∀ C : ℕ → ℕ → ℕ, NSFieldNumberField.NSFieldCharZero.FieldNumberFieldZero → ZeroLtImpLeImp C → UnramifiedOutsideWith2
      (powAddOne C)

def ImpUnramifiedOutsideWith2Imp : Prop :=
  ∀ C : ℕ → ℕ → ℕ, UnramifiedOutsideWith2 C → DiscriminantMultiplicityWith2 C

def ImpDiscriminantMultiplicityWith2Imp : Prop :=
  ∀ C : ℕ → ℕ → ℕ, DiscriminantMultiplicityWith2 C → NearlyLinearWith2 C

def ImpSubfieldsPrimeImp : Prop :=
  ∀ C : ℕ → ℕ → ℕ, NSFieldNumberField.NSFieldCharZero.Subfields2PrimeImp → UnramifiedOutsideWith2 C → MalleUpperWith2
      C

def ImpFieldNumberImpFieldCharImp : Prop := ∀ C : ℕ → ℕ → ℕ, NSFieldNumberField.NSFieldCharZero.FieldNumberFieldFieldNumberFieldAlgebra →
    NSFieldNumberField.NSFieldCharZero.FieldCharZeroFieldAlgebraFiniteDimensional →
  UnramifiedOutsideWith2 C → ZeroLtImpImp (powMulSum C)

def ImpZeroLtImp : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ, ZeroLtImpImp C → ClassGroupTorsionWith2 C

end ExplicitBounds2.CountingFieldsBounds2.NSFieldNumberField2
