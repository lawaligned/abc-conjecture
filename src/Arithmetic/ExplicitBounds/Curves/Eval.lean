import Arithmetic.ExplicitBounds.Curves.CoeffNeZero

noncomputable section

namespace ExplicitBounds2.Curves

open Polynomial

section
variable {K : Type} [Field K]

def eval₂RingHomMapRingHomMul (a : ℕ) : K[X][X] →+* K[X][X] :=
  eval₂RingHom (mapRingHom C) (C X * X ^ a)

private theorem eval₂RingHomMapRingHomMul_coeff_eq_mul (a : ℕ) (u : K[X][X]) (m i : ℕ) :
    ((eval₂RingHomMapRingHomMul a u).coeff m).coeff i =
      if a * i ≤ m then (u.coeff i).coeff (m - a * i) else 0 := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i' c =>
    have h : eval₂RingHomMapRingHomMul a (monomial i' c) = (c.map C * C (X ^ i')) * X ^ (a * i') := by
      rw [eval₂RingHomMapRingHomMul, coe_eval₂RingHom, eval₂_monomial, coe_mapRingHom, mul_pow, ← C_pow,
        ← pow_mul]
      ring
    rw [h, coeff_mul_X_pow', coeff_monomial]
    by_cases hi : i = i'
    · subst hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all
    · have hi' : i' ≠ i := Ne.symm hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all

private theorem eval₂RingHomMapRingHomMul_natDegree_le {a n : ℕ} {u : K[X][X]} (hu : CoeffNeZero a (n : ℤ) u) :
    (eval₂RingHomMapRingHomMul a u).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  ext i
  rw [eval₂RingHomMapRingHomMul_coeff_eq_mul, coeff_zero]
  split_ifs with h
  · by_cases hc : u.coeff i = 0
    · simp [hc]
    · have h' : (u.coeff i).natDegree + a * i ≤ n := by exact_mod_cast hu i hc
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

private theorem coeff_natDegree_add_mul {a i : ℕ} {u : K[X][X]} (hc : u.coeff i ≠ 0) :
    (u.coeff i).natDegree + a * i ≤ (eval₂RingHomMapRingHomMul a u).natDegree ∧ eval₂RingHomMapRingHomMul a u ≠ 0 := by
  have h : (eval₂RingHomMapRingHomMul a u).coeff ((u.coeff i).natDegree + a * i) ≠ 0 := fun h => by
    have := congrArg (coeff · i) h
    simp only [eval₂RingHomMapRingHomMul_coeff_eq_mul, Nat.le_add_left, ite_true, Nat.add_sub_cancel,
      coeff_zero] at this
    exact leadingCoeff_ne_zero.mpr hc this
  exact ⟨le_natDegree_of_ne_zero h, fun h0 => h (by rw [h0, coeff_zero])⟩

private theorem coeffNe_mul_natDegree {a : ℕ} {u : K[X][X]}
    (h : (eval₂RingHomMapRingHomMul a u).natDegree ≤ a * u.natDegree) : CoeffNeZero a (a * u.natDegree : ℕ) u :=
  fun i hi => by exact_mod_cast (coeff_natDegree_add_mul hi).1.trans h

theorem fieldEq2 : Curves.FieldEqMul := by
  intro K _ a N G G₁ G₂ hG h₁ h₂ hN hw
  have h6 := eval₂RingHomMapRingHomMul_natDegree_le hw
  have l₁ := coeff_natDegree_add_mul (a := a) (h₁.coeff_natDegree ▸ one_ne_zero)
  have l₂ := coeff_natDegree_add_mul (a := a) (h₂.coeff_natDegree ▸ one_ne_zero)
  rw [h₁.coeff_natDegree, natDegree_one, zero_add] at l₁
  rw [h₂.coeff_natDegree, natDegree_one, zero_add] at l₂
  rw [← hN, hG, h₁.natDegree_mul h₂, map_mul, natDegree_mul l₁.2 l₂.2, mul_add] at h6
  exact ⟨coeffNe_mul_natDegree (by omega), coeffNe_mul_natDegree (by omega)⟩

end

end ExplicitBounds2.Curves
