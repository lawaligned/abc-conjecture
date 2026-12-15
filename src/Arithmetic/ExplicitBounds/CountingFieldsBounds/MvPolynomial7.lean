import Arithmetic.V.NSExistsFiniteImp.MvPolynomialImpZeroLt
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2
namespace NSCommRingFintype
open Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace MvPolynomialImpFinImp

def sumMul {d : ℕ} {τ : Type} (u : Fin d → τ) : Polynomial (MvPolynomial τ ℤ) :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (X (u i)) * Polynomial.X ^ (i : ℕ)

theorem bounded2_add_sumMul_coeff {d : ℕ} {τ : Type} (u : Fin d → τ) (k : ℕ) :
    Bounded2 (d + 2) ((sumMul u).coeff k) := by
  have h₁ : Bounded2 (d + 1) ((Polynomial.X ^ d : Polynomial (MvPolynomial τ ℤ)).coeff k) := by
    rw [Polynomial.coeff_X_pow]
    split_ifs
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (g := 1) (by omega)
        (by simpa using NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2 (σ := τ) (g := 1) (m := 1)
              (by norm_num))
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial _
  have h₂ : Bounded2 (d + 1)
      ((∑ i : Fin d, Polynomial.C (X (u i) : MvPolynomial τ ℤ) * Polynomial.X ^
          (i : ℕ)).coeff k) := by
    rw [Polynomial.finsetSum_coeff]
    have h := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_sum_mem2 (g := 1) Finset.univ
      (fun i : Fin d => (Polynomial.C (X (u i) : MvPolynomial τ ℤ) * Polynomial.X ^
          (i : ℕ)).coeff k)
      (fun i _ => by
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _
        · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial _)
    rw [Finset.card_univ, Fintype.card_fin, add_comm] at h
    exact h
  rw [sumMul, Polynomial.coeff_add]
  exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
      (by omega) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_one_add2 h₁ h₂)

theorem sumMul_map_aeval_mvPolynomial {d : ℕ} {τ A : Type} [CommRing A] [Nontrivial A] (u : Fin d → τ)
    (z : Fin d → A) (y : τ → A)
    (hy : y ∘ u = NSCommRingFintype.fn273 z) :
    (sumMul u).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom =
      ∏ a, (Polynomial.X - Polynomial.C (z a)) := by
  set P : Polynomial A := ∏ a, (Polynomial.X - Polynomial.C (z a)) with hP
  have m2 : P.Monic := Polynomial.monic_prod_of_monic _ _ fun a _
      => Polynomial.monic_X_sub_C (z a)
  have h6 : P.natDegree = d := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
    simp
  conv_rhs => rw [m2.as_sum, h6, ← Fin.sum_univ_eq_sum_range
      (fun i => Polynomial.C (P.coeff i) * Polynomial.X ^ i) d]
  rw [sumMul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 2
  have := congrFun hy i
  simp only [Function.comp_apply] at this
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, this, NSCommRingFintype.fn273, hP]

theorem optionEquivLeft_map_aeval_mvPolynomial {τ A : Type} [CommRing A] (x : A) (y : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    ((optionEquivLeft ℤ τ H).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom).eval x =
      aeval (fun o : Option τ => o.elim x y) H := by
  simp only [AlgHom.toRingHom_eq_coe]
  induction H using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

end MvPolynomialImpFinImp

open MvPolynomialImpFinImp in
theorem mvPolynomial15 : NSCommRingFintype.MvPolynomialImpFinImp := by
  intro _ g d τ u H hH
  classical
  have hh : NatDegreeLeAndBounded2Coeff g (optionEquivLeft ℤ τ H) :=
      NSAlgOfSize.NS17.MvPolynomialLeImp.natDegree_optionEquivLeft3 hH
  refine ⟨Polynomial.resultant (sumMul u) (optionEquivLeft ℤ τ H) d g, ?_, ?_⟩
  · have hM : ∀ i j, Bounded2 (d + g + 2)
      (Polynomial.sylvester (sumMul u) (optionEquivLeft ℤ τ H) d g i j) := by
      intro i j
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by omega) (hh.2 _)
        · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial _
      | right j₁ =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by omega) (bounded2_add_sumMul_coeff u _)
        · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial _
    have h8 := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_card_mul_add_card_det _ hM
    rw [Fintype.card_fin] at h8
    refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 ?_ h8
    nlinarith
  · intro A _ z y hy
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    set φ : MvPolynomial τ ℤ →+* A := (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom with hφ
    have hle : ((optionEquivLeft ℤ τ H).map φ).natDegree ≤ g :=
        Polynomial.natDegree_map_le.trans hh.1
    have h6 : (∏ a, (Polynomial.X - Polynomial.C (z a))).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
      simp
    have h9 := Polynomial.resultant_prod_left Finset.univ
        (fun a => Polynomial.X - Polynomial.C (z a))
      ((optionEquivLeft ℤ τ H).map φ) g (by simp) hle
    rw [h6] at h9
    calc aeval y (Polynomial.resultant (sumMul u) (optionEquivLeft ℤ τ H) d g)
        = φ (Polynomial.resultant (sumMul u) (optionEquivLeft ℤ τ H) d g) := rfl
      _ = Polynomial.resultant ((sumMul u).map φ) ((optionEquivLeft ℤ τ H).map φ) d g :=
          (Polynomial.resultant_map_map _ _ _ _ φ).symm
      _ = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H := by
          rw [hφ, sumMul_map_aeval_mvPolynomial u z y hy, ← hφ, h9]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hle, hφ,
            optionEquivLeft_map_aeval_mvPolynomial]

end ExplicitBounds2.CountingFieldsBounds2.NSCommRingFintype
