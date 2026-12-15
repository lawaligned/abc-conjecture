import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.EqGtDefClassicalValuationField

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open Polynomial NumberField IsDedekindDomain NS393.NSAddLePow

private theorem zero_fin_imp_eq (f3 : FieldNumberFieldFinImpSmul) {F : Type} [Field F] [NumberField F]
    {d : ℕ} (x₀ : F) :
    NSAddLePow.fn75 x₀ (0 : Fin d → ℚ) = 0 := by
  have h := f3 F d x₀ 1 0 0
  simp only [one_smul, add_zero, Rat.cast_one, one_mul] at h
  simpa using h

private theorem sum_mem_smul_eq (f3 : FieldNumberFieldFinImpSmul) {F : Type} [Field F] [NumberField F]
    {d : ℕ} (x₀ : F)
    {ι : Type} (t : Finset ι) (c : ι → ℚ) (u : ι → Fin d → ℚ) :
    NSAddLePow.fn75 x₀ (∑ b ∈ t, c b • u b) = ∑ b ∈ t, (c b : F) * NSAddLePow.fn75 x₀ (u b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_fin_imp_eq f3 x₀
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, f3 F d x₀ (c a) (u a), ih]

private theorem mul_eq_sum_smul {s d : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (a : Fin s) :
    (C * v) a = ∑ b, C a b • v b := by
  funext l
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem eqGt_mul_eq_castHom (f3 : FieldNumberFieldFinImpSmul) {F L : Type} [Field F] [NumberField F]
    [Field L] [CharZero L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) :
    eqGtDefClassicalValuationField x₀ ψ (C * v) = (Rat.castHom L).mapMatrix C * eqGtDefClassicalValuationField x₀ ψ v := by
  ext a a'
  rw [Matrix.mul_apply]
  simp only [eqGtDefClassicalValuationField, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Rat.coe_castHom]
  rw [mul_eq_sum_smul, sum_mem_smul_eq f3 x₀ Finset.univ (C a) (fun b => v b), map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_mul, map_ratCast]

theorem fieldNumber56 : FieldNumberImpFieldNumberStructureLinearMul := by
  intro f3 F L _ _ _ _ d s x₀ ψ C v
  rw [eqGt_mul_eq_castHom f3, Matrix.det_mul, ← RingHom.map_det, Rat.coe_castHom]

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
