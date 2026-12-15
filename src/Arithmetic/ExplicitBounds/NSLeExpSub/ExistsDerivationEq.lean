import Arithmetic.V.EqCompToLinearMap
import Arithmetic.V.FinrankVariable
import Arithmetic.V.RingHomEquivAdd.FiniteDimensionalIffFiniteDimensional

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

omit [IsAlgClosed k] [Struct69 k F] in
variable (k) in
def TranscendentalAndIsSeparable (x : F) : Prop := Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F

omit [IsAlgClosed k] [Struct69 k F] in
variable (k) in
open Classical in
def existsDerivationEq (x : F) : Derivation k F F :=
  if h : ∃ d : Derivation k F F, d x = 1 then h.choose else 0

variable (k) in
def existsDerivationVariableDef (x : F) (P : fn3 k F) : ℤ := P.fn66 (existsDerivationEq k P.u x)

variable (k) in
open Classical in
def supportEqGt (x : F) : impVariableDef k F :=
  if h : (Function.support fun P : fn3 k F => existsDerivationVariableDef k x P).Finite then Finsupp.ofSupportFinite _ h
  else 0

variable (k) in
def smul2 (x : F) (n : ℕ) : Submodule k F := eqGtEq4 ((n : ℤ) • supportEqGt k x)

end ExplicitBounds2.NSLeExpSub
