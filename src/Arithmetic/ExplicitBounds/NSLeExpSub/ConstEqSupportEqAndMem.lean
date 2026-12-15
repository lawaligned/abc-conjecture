import Arithmetic.ExplicitBounds.NSLeExpSub.SumMulAevalDivOfNatDegreeLe

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

private theorem mul_zero_eq_zero2 {x : F} (hx : TranscendentalAndIsSeparable k x) (P : fn3 k F) :
    mul3 k x P 0 = 0 :=
  mul_eq_zero13 hx P (by simp)

private theorem mul_eq_zero10 {x : F} (hx : TranscendentalAndIsSeparable k x) {D : impVariableDef k F}
    {α : fn3 k F → F} (hα : α ∈ firstCoords D) {P : fn3 k F} (hP : D P ≤ supportEqGt k x P) :
    mul3 k x P (α P) = 0 := by
  refine mul_eq_zero13 hx P ?_
  rw [map_mul]
  rcases eq_or_ne (existsDerivationEq k P.u x) 0 with hd | hd
  · simp [hd]
  have h6 : existsDerivationVariableDef k x P = P.fn66 (existsDerivationEq k P.u x) := rfl
  rw [supportEq_eq_existsDerivation hx P, h6] at hP
  calc P.1 (α P) * P.1 (existsDerivationEq k P.u x)
      ≤ WithZero.exp (D P) * WithZero.exp (-P.fn66 (existsDerivationEq k P.u x)) := by
        rw [← P.one_eq10 hd]
        exact mul_le_mul' (hα P) le_rfl
    _ ≤ 1 := by
        rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega

private theorem support_eq_gt_mul {x : F} (hx : TranscendentalAndIsSeparable k x) {α : fn3 k F → F}
    (hα : α ∈ carrierEqAbsExistsMem k F) : (Function.support fun P => mul3 k x P (α P)).Finite := by
  obtain ⟨D, hD⟩ := hα
  refine (D - supportEqGt k x).support.finite_toSet.subset fun P hP => ?_
  simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff,
    Finsupp.coe_sub, Pi.sub_apply] at hP ⊢
  exact fun h => hP (mul_eq_zero10 hx hD (by omega))

private def eqSumMulOneMap_add' {x : F} (hx : TranscendentalAndIsSeparable k x) : (carrierEqAbsExistsMem k F).restrictScalars k →ₗ[k] k where
  toFun α := ∑ᶠ P : fn3 k F, mul3 k x P (α.1 P)
  map_add' α β := by
    simp only [Submodule.coe_add, Pi.add_apply, mul_add_eq_mul3 hx]
    exact finsum_add_distrib (support_eq_gt_mul hx α.2) (support_eq_gt_mul hx β.2)
  map_smul' c α := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, mul_algebraMap_mul_eq hx,
      RingHom.id_apply]
    exact (mul_finsum _ _).symm

theorem constEq_supportEq_and_mem {x : F} (hx : TranscendentalAndIsSeparable k x) :
    ∃ ω : (fn3 k F → F) →ₗ[k] k, ConstEqGt ω (supportEqGt k x) ∧
      ∀ α ∈ carrierEqAbsExistsMem k F, ω α = ∑ᶠ P : fn3 k F, mul3 k x P (α P) := by
  classical
  obtain ⟨ω, e⟩ := LinearMap.exists_extend (p := (carrierEqAbsExistsMem k F).restrictScalars k) (eqSumMulOneMap_add' hx)
  have e' : ∀ α ∈ carrierEqAbsExistsMem k F, ω α = ∑ᶠ P : fn3 k F, mul3 k x P (α P) :=
    fun α h => LinearMap.congr_fun e ⟨α, h⟩
  refine ⟨ω, ⟨fun f => (e' _ (eq_gt_mem_carrierEq f)).trans (sum_mul_eq_zero hx f), fun D => ⟨?_, ?_⟩⟩,
    e'⟩
  · intro h
    by_contra hle
    rw [Finsupp.le_def] at hle
    push Not at hle
    obtain ⟨P, hP⟩ := hle
    have hd : existsDerivationEq k P.u x ≠ 0 := (transcendentalAnd_iff_existsDerivation_ne (transcendentalAnd2 P)).1 hx
    have h6 : existsDerivationVariableDef k x P = P.fn66 (existsDerivationEq k P.u x) := rfl
    rw [supportEq_eq_existsDerivation hx P, h6] at hP
    have hα : Pi.single P (P.u⁻¹ * (existsDerivationEq k P.u x)⁻¹) ∈ firstCoords D := fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Pi.single_eq_same, map_mul, map_inv₀, map_inv₀, Q.one_eq_exp_sub_one_and_eq.1, Q.one_eq10 hd,
          ← WithZero.exp_neg, ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
        omega
      · simp [Pi.single_eq_of_ne hQ]
    have h1 : mul3 k x P (P.u⁻¹ * (existsDerivationEq k P.u x)⁻¹) = 1 := by
      have hu : mul3 k P.u P (P.u ^ (-1 : ℤ)) = 1 := by
        simpa using mul_pow_eq_sub_one_zero (k := k) P (-1)
      simp only [mul3, zpow_neg_one, existsDerivation_eq_one (transcendentalAnd2 P), mul_one] at hu ⊢
      rwa [inv_mul_cancel_right₀ hd]
    have h0 := h _ hα
    rw [e' _ ⟨D, hα⟩, finsum_eq_single _ P fun Q hQ => by
      simp [Pi.single_eq_of_ne hQ, mul_zero_eq_zero2 hx], Pi.single_eq_same, h1] at h0
    exact one_ne_zero h0
  · intro hle α hα
    rw [e' α ⟨D, hα⟩]
    exact finsum_eq_zero_of_forall_eq_zero fun P =>
      mul_eq_zero10 hx hα (Finsupp.le_def.1 hle P)

end ExplicitBounds2.NSLeExpSub
