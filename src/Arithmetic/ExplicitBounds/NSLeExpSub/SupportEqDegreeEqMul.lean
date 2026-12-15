import Arithmetic.ExplicitBounds.NSLeExpSub.ConstEqSupportEqAndMem

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

theorem finrankVariable_supportEq {x : F} (hx : TranscendentalAndIsSeparable k x) : FinrankVariableAddExistsGenus (supportEqGt k x) := by
  obtain ⟨ω, hω, -⟩ := constEq_supportEq_and_mem hx
  exact hω.finrankVariable

theorem supportEq_degree_eq_mul {x : F} (hx : TranscendentalAndIsSeparable k x) :
    (supportEqGt k x).degree = 2 * (existsGenus2Zero k F : ℤ) - 2 ∧ finrankVariableDef (supportEqGt k x) = existsGenus2Zero k F :=
  (finrankVariable_supportEq hx).wdeg

theorem finrank_smul_eq_mul {x : F} (hx : TranscendentalAndIsSeparable k x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ existsGenus2Zero k F) :
    (Module.finrank k (smul2 k x n) : ℤ) = (2 * n - 1) * ((existsGenus2Zero k F : ℤ) - 1) := by
  obtain ⟨h6, -⟩ := supportEq_degree_eq_mul hx
  have h8 := finrankVariable_supportEq hx ((n : ℤ) • supportEqGt k x)
  have hsub : supportEqGt k x - (n : ℤ) • supportEqGt k x = (1 - (n : ℤ)) • supportEqGt k x := by
    rw [sub_smul, one_smul]
  have hneg : (supportEqGt k x - (n : ℤ) • supportEqGt k x).degree < 0 := by
    rw [hsub, map_zsmul, h6, smul_eq_mul]
    have h1 : (1 : ℤ) - n < 0 := by omega
    have h2 : (0 : ℤ) < 2 * (existsGenus2Zero k F : ℤ) - 2 := by omega
    nlinarith
  have h9 : finrankVariableDef (supportEqGt k x - (n : ℤ) • supportEqGt k x) = 0 := by
    rw [finrankVariableDef, eqGt_eq_bot hneg, finrank_bot]
  rw [h9, map_zsmul, h6, smul_eq_mul] at h8
  change (finrankVariableDef ((n : ℤ) • supportEqGt k x) : ℤ) = _
  push_cast at h8
  linear_combination h8

end ExplicitBounds2.NSLeExpSub

end

end
