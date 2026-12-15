import Arithmetic.ExplicitBounds.NSAlgOfSize.CommRingFieldCharZero

section

noncomputable section
namespace ExplicitBounds2.NSAlgOfSize.NS17.Pred13
open MvPolynomial

namespace CommRingFieldCharZero

variable {S N : Type} [CommRing S] [DecidableEq N]

def ofCoeffMapRangeMap_zero (f : S →+ S) (P : MvPolynomial N S) : MvPolynomial N S :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f f.map_zero P.coeff)

omit [DecidableEq N] in
theorem ofCoeff_coeff_eq_coeff (f : S →+ S) (P : MvPolynomial N S) (m : N →₀ ℕ) :
    (ofCoeffMapRangeMap_zero f P).coeff m = f (P.coeff m) := rfl

theorem eval_eq_eval_ofCoeff (D : Derivation ℤ S S) (z : N → S) (d : S) (k : N)
    (hD : ∀ j, D (z j) = if k = j then d else 0) (P : MvPolynomial N S) :
    D (eval z P) = eval z (ofCoeffMapRangeMap_zero D.toLinearMap.toAddMonoidHom P + C d * pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : ofCoeffMapRangeMap_zero D.toLinearMap.toAddMonoidHom (C c : MvPolynomial N S) = C (D c) := by
      ext m
      simp only [ofCoeff_coeff_eq_coeff, coeff_C]
      split_ifs <;> simp
    simp [h]
  | add p q hp hq =>
    have h : ofCoeffMapRangeMap_zero D.toLinearMap.toAddMonoidHom (p + q) =
        ofCoeffMapRangeMap_zero D.toLinearMap.toAddMonoidHom p + ofCoeffMapRangeMap_zero D.toLinearMap.toAddMonoidHom q := by
      ext m
      simp [ofCoeff_coeff_eq_coeff]
    rw [h]
    simp only [map_add, eval_mul, mul_add] at hp hq ⊢
    rw [hp, hq]
    ring
  | mul_X p j hp =>
    have h : ofCoeffMapRangeMap_zero D.toLinearMap.toAddMonoidHom (p * X j) =
        ofCoeffMapRangeMap_zero D.toLinearMap.toAddMonoidHom p * X j := by
      ext m
      simp only [ofCoeff_coeff_eq_coeff, coeff_mul_X']
      split_ifs <;> simp
    rw [eval_mul, eval_X, Derivation.leibniz, hp, hD, h, Derivation.leibniz, pderiv_X]
    by_cases hkj : k = j
    · subst hkj
      simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_eq_same, ite_true,
          map_one]
      ring
    · simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_apply, hkj, Ne.symm hkj,
        ite_false, map_zero]
      ring

theorem eval_eq_coeff_zero {F : Type} [CommRing F] (φ : S →+* F) (z : N → S) (hz : ∀ j, φ (z j) = 0)
    (P : MvPolynomial N S) : φ (eval z P) = φ (P.coeff 0) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j _ => simp [coeff_mul_X', hz]

theorem coeff_eq_zero_of_mvPolynomial_imp {F : Type} [Field F] [CharZero F] (φ : S →+* F) (z : N → S) (d : S)
    (D : N → Derivation ℤ S S) (hz : ∀ j, φ (z j) = 0) (hd : φ d ≠ 0)
    (hD : ∀ k j, D k (z j) = if k = j then d else 0) :
    ∀ (n : ℕ) (P : MvPolynomial N S) (β : N →₀ ℕ), β.degree = n → eval z P = 0 →
      (∀ α : N →₀ ℕ, α.degree < n → P.coeff α = 0) → φ (P.coeff β) = 0
  | 0, P, β, hβ, hP, _ => by
    rw [(Finsupp.degree_eq_zero_iff β).1 hβ, ← eval_eq_coeff_zero φ z hz P, hP, map_zero]
  | n + 1, P, β, hβ, hP, x2 => by
    obtain ⟨k, hk⟩ : ∃ k, β k ≠ 0 := by
      by_contra h
      have : β = 0 := Finsupp.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩
      simp [this] at hβ
    have hle : Finsupp.single k 1 ≤ β := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
    have hβ' : β - Finsupp.single k 1 + Finsupp.single k 1 = β := tsub_add_cancel_of_le hle
    have h6 : (β - Finsupp.single k 1).degree = n := by
      have := congrArg Finsupp.degree hβ'
      rw [map_add, Finsupp.degree_single, hβ] at this
      omega
    set Q := ofCoeffMapRangeMap_zero (D k).toLinearMap.toAddMonoidHom P + C d * pderiv k P with hQ
    have hQz : eval z Q = 0 := by rw [← eval_eq_eval_ofCoeff (D k) z d k (hD k), hP, map_zero]
    have h8 : ∀ α : N →₀ ℕ, α.degree < n → Q.coeff α = 0 := by
      intro α hα
      have h₁ : P.coeff α = 0 := x2 α (by omega)
      have h₂ : P.coeff (α + Finsupp.single k 1) = 0 :=
        x2 _ (by rw [map_add, Finsupp.degree_single]; omega)
      simp [hQ, ofCoeff_coeff_eq_coeff, coeff_C_mul, coeff_pderiv, h₁, h₂]
    have key := coeff_eq_zero_of_mvPolynomial_imp φ z d D hz hd hD n Q (β - Finsupp.single k 1) h6 hQz h8
    have h₀ : P.coeff (β - Finsupp.single k 1) = 0 := x2 _ (by omega)
    rw [hQ] at key
    simp [ofCoeff_coeff_eq_coeff, coeff_C_mul, coeff_pderiv, hβ', h₀, hd] at key
    exact key.resolve_right (Nat.cast_add_one_ne_zero _)

end CommRingFieldCharZero

theorem commRing10 : CommRingFieldCharZero := by
  intro S F N _ _ _ _ _ φ z d D P β hz hd hD hP h6
  refine CommRingFieldCharZero.coeff_eq_zero_of_mvPolynomial_imp φ z d D hz hd hD _ P β rfl hP fun α hα => ?_
  by_contra h
  exact absurd (h6 α (mem_support_iff.2 h)) (not_le.2 hα)

end ExplicitBounds2.NSAlgOfSize.NS17.Pred13
