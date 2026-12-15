import Arithmetic.ExplicitBounds.NSLeExpSub.SupportEqDegreeEqMul

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

theorem finrankVariable_sub_pointOf_sub {D : impVariableDef k F} (hD : 2 * (existsGenus2Zero k F : ℤ) + 1 ≤ D.degree) (P Q : fn3 k F) :
    (finrankVariableDef (D - pointOf P - pointOf Q) : ℤ) = finrankVariableDef D - 2 := by
  obtain ⟨ω, W, hW⟩ := constEq2 (k := k) (F := F)
  have hC := hW.finrankVariable
  have x2 := hC.wdeg.1
  have key : ∀ E : impVariableDef k F, 2 * (existsGenus2Zero k F : ℤ) - 2 < E.degree →
      (finrankVariableDef E : ℤ) + existsGenus2Zero k F = E.degree + 1 := fun E hE => by
    have h := hC E
    have : finrankVariableDef (W - E) = 0 := by
      rw [finrankVariableDef, eqGt_eq_bot (by rw [map_sub]; omega), finrank_bot]
    rw [this] at h
    simpa using h
  have hP : (pointOf P : impVariableDef k F).degree = 1 := Finsupp.degree_single P 1
  have hQ : (pointOf Q : impVariableDef k F).degree = 1 := Finsupp.degree_single Q 1
  have a := key D (by omega)
  have b := key (D - pointOf P - pointOf Q) (by rw [map_sub, map_sub]; omega)
  rw [map_sub, map_sub] at b
  omega

end ExplicitBounds2.NSLeExpSub
