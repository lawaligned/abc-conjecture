import Arithmetic.ExplicitBounds.NSLeExpSub.ZeroLeOfIsIntegralAdjoin

section

noncomputable section

open NS287.V IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Pointwise
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

variable {x : F} (hx : TranscendentalAndIsSeparable k x)
include hx

theorem aeval_derivative_minpoly_mul {y : F} (hy : ∀ P : fn3 k F, 0 ≤ P.fn66 x → 0 ≤ P.fn66 y)
    (hgen : IntermediateField.adjoin k {x, y} = ⊤) (f : F)
    (hf : ∀ P : fn3 k F, 0 ≤ P.fn66 x → 0 ≤ P.fn66 f) :
    Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) * f ∈ Algebra.adjoin k {x, y} := by
  classical
  have : FiniteDimensional k⟮x⟯ F := finiteDimensional4 hx.1
  have : Algebra.IsSeparable k⟮x⟯ F := hx.2
  have : UniqueFactorizationMonoid (Algebra.adjoin k {x}) :=
    Transcendental.uniqueFactorizationMonoid_adjoin (h := hx.1)
  have h6 : IsIntegral (Algebra.adjoin k {x}) y := (zero_le_of_isIntegral_adjoin hx y).mpr hy
  have h8 : IsIntegral (Algebra.adjoin k {x}) f := (zero_le_of_isIntegral_adjoin hx f).mpr hf
  have h9 : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have h10 : k⟮x⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen
  have htop : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h9.isAlgebraic, h10]
    rfl
  have key := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {x}) k⟮x⟯ htop h6
  have hmem : f ∈ (Algebra.traceForm k⟮x⟯ F).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {x}) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have ha' : IsIntegral (Algebra.adjoin k {x}) a :=
      adjoin_le_integralClosure h6 ha
    have ht := Algebra.isIntegral_trace (L := k⟮x⟯) (h8.mul ha')
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨r, hr⟩
  rw [key, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨s, hs, rfl⟩ := hmem
  have h11 : Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h11, one_mul, Set.insert_eq,
    Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hs

end ExplicitBounds2.NSLeExpSub
