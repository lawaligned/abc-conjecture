import Arithmetic.ExplicitBounds.CountingFieldsBounds.ElimEqGtRenameOne
import Arithmetic.ExplicitBounds.CountingFieldsBounds.SumRenameInl
import Arithmetic.ExplicitBounds.CountingFieldsBounds.MvPolynomial4

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
open Fintype (card)

namespace MvPolynomialImpFinImpImpFintypeImp

theorem mul_pow_add_one_le_mul_add (h : ℕ) :
    ∀ k : ℕ, 16 * (CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFinImpImpAndJump.fn166^[k] h + 1) ≤ (16 * (h + 1)) ^ 2 ^ k
  | 0 => by rw [Function.iterate_zero, id, pow_zero, pow_one]
  | k + 1 => by
    have ih := mul_pow_add_one_le_mul_add h k
    rw [Function.iterate_succ_apply', pow_succ 2 k, pow_mul]
    generalize CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFinImpImpAndJump.fn166^[k] h = a at ih ⊢
    generalize (16 * (h + 1)) ^ 2 ^ k = P at ih ⊢
    unfold CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFinImpImpAndJump.fn166
    calc 16 * ((4 * a + 1) ^ 2 + 1) ≤ (16 * (a + 1)) ^ 2 := by nlinarith
      _ ≤ P ^ 2 := Nat.pow_le_pow_left ih 2

theorem pow_mul_add_one_le_mulAdd_mul {d g : ℕ} (hd : d ≤ g) :
    CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFinImpImpAndJump.fn166^[d] (2 * g + 1) ≤ mulAddOne (2 * g + 1) := by
  have h₁ := mul_pow_add_one_le_mul_add (2 * g + 1) d
  have h₂ : 16 * (2 * g + 1 + 1) ≤ (8 * (2 * g + 1 + 1)) ^ 2 := by nlinarith
  have h₃ : 2 ^ (d + 1) ≤ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold mulAddOne
  calc CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFinImpImpAndJump.fn166^[d] (2 * g + 1) ≤
        16 * (CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFinImpImpAndJump.fn166^[d] (2 * g + 1) + 1) := by omega
    _ ≤ (16 * (2 * g + 1 + 1)) ^ 2 ^ d := h₁
    _ ≤ ((8 * (2 * g + 1 + 1)) ^ 2) ^ 2 ^ d := Nat.pow_le_pow_left h₂ _
    _ = (8 * (2 * g + 1 + 1)) ^ 2 ^ (d + 1) := by
      rw [← pow_mul, pow_succ 2 d, Nat.mul_comm 2 (2 ^ d)]
    _ ≤ (8 * (2 * g + 1 + 1)) ^ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by omega) h₃

end MvPolynomialImpFinImpImpFintypeImp

theorem mvPolynomial24 : MvPolynomialImpFinImpImpFintypeImp := by
  intro field133 roots g d σ _ x hd hx
  have hH : Bounded2 (2 * g + 1) (CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpLift.sumRenameInl x) :=
    CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpLift.bounded2_4 field133
        (by omega) (CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpLift.bounded2_add_one_add field133 x hx)
  obtain ⟨R, hR, x2⟩ := CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFinImpImpAndJump.fin_aeval_elim_comp field133 roots d (2 * g
      + 1) d
      (σ ⊕ Fin d)
    Sum.inr (CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpLift.sumRenameInl x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, x3, -⟩ :=
      field133 σ (Fin d) (CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpFinImpImpAndJump.fn166^[d] (2 * g + 1)) 0 0 0
    exact CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpLift.bounded2_4 field133 (MvPolynomialImpFinImpImpFintypeImp.pow_mul_add_one_le_mulAdd_mul
        (by omega))
        (x3 R hR α)
  · have hy : (Sum.elim X (C ∘ fn273 z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
        fn273 (C ∘ z) := by
      rw [CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpLift.comp_eq_comp]; rfl
    have h := x2 (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ fn273 z)) hy
    rw [CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpLift.aeval_elim_comp_imp] at h
    simp only [CountingFieldsBounds2.NSCommRingFintype.MvPolynomialImpLift.aeval_elim_comp_elim] at h
    rw [← h, coeff_map]
    rfl

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
