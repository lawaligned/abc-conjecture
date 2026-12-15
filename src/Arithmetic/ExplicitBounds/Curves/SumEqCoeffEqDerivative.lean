import Arithmetic.ExplicitBounds.Curves.CoeffNeZero

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial

section
variable {K : Type} [Field K]

private theorem sumEq_coeff_eq_derivative (u : K[X][X]) (n : ℕ) :
    (sumEqGtMonomialDerivative u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [sumEqGtMonomialDerivative, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

private theorem sumEq_sub_eq_sumEq (u v : K[X][X]) : sumEqGtMonomialDerivative (u - v) = sumEqGtMonomialDerivative u - sumEqGtMonomialDerivative v :=
  Polynomial.ext fun n => by simp only [sumEq_coeff_eq_derivative, coeff_sub, derivative_sub]

private theorem sumEq_mul_eq_sumEq_mul_add_mul (u v : K[X][X]) : sumEqGtMonomialDerivative (u * v) = sumEqGtMonomialDerivative u * v + u * sumEqGtMonomialDerivative v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, sumEq_coeff_eq_derivative, coeff_mul, derivative_sum, derivative_mul,
      Finset.sum_add_distrib]

private theorem subMul_sub_eq_subMul (G u v : K[X][X]) :
    sub_mul_mul_sub G (u - v) = sub_mul_mul_sub G u - sub_mul_mul_sub G v := by
  simp only [sub_mul_mul_sub, sumEq_sub_eq_sumEq, derivative_sub]; ring

private theorem subMul_mul_eq_subMul_mul_add_mul (G u v : K[X][X]) :
    sub_mul_mul_sub G (u * v) = sub_mul_mul_sub G u * v + u * sub_mul_mul_sub G v := by
  simp only [sub_mul_mul_sub, sumEq_mul_eq_sumEq_mul_add_mul, derivative_mul]; ring

private theorem subMul_eq_zero (G : K[X][X]) : sub_mul_mul_sub G G = 0 := by
  simp only [sub_mul_mul_sub]; ring

private theorem subMul_pow_eq_mul (G u : K[X][X]) (n : ℕ) :
    sub_mul_mul_sub G (u ^ n) = n * u ^ (n - 1) * sub_mul_mul_sub G u := by
  induction n with
  | zero =>
    have h : sumEqGtMonomialDerivative (1 : K[X][X]) = 0 := Polynomial.ext fun n => by
      rw [sumEq_coeff_eq_derivative, coeff_one]; split_ifs <;> simp
    simp [sub_mul_mul_sub, h]
  | succ n ih =>
    rw [pow_succ, subMul_mul_eq_subMul_mul_add_mul, ih]
    cases n <;> simp [pow_succ]
    ring

private theorem subMul_pow_eq_zero (p : ℕ) [CharP K p] (G u : K[X][X]) :
    sub_mul_mul_sub G (u ^ p) = 0 := by
  rw [subMul_pow_eq_mul, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem dvd_subMul2 {G x : K[X][X]} (h : G ∣ x) : G ∣ sub_mul_mul_sub G x := by
  obtain ⟨y, rfl⟩ := h
  rw [subMul_mul_eq_subMul_mul_add_mul, subMul_eq_zero, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem Pred52.sub_mul_mul_sub {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : One_leOneLe p a N G b c Δ) {q qs k1 R R' : K[X][X]}
    (h : Pred52 p G b c Δ q qs k1 R R') :
    Pred52 p G b c Δ
      (sub_mul_mul_sub G q - derivative G * powSubOneStructureOneLe p * k1 + sumEqGtMonomialDerivative G * X ^ (p - 1) * qs)
      (sub_mul_mul_sub G qs) (sub_mul_mul_sub G k1)
      (sub_mul_mul_sub G R - derivative G * powSubOneStructureOneLe p * R') (sub_mul_mul_sub G R') := by
  obtain ⟨h₁, h₂⟩ := h
  have hΔ : Curves.sub_mul_mul_sub G (C (Δ ^ p)) = 0 := by
    rw [map_pow]; exact subMul_pow_eq_zero p G _
  have hb := subMul_pow_eq_zero p G b
  have x2 := subMul_pow_eq_zero p G (sumEqGtMonomialDerivative G)
  have hc : Curves.sub_mul_mul_sub G c =
      derivative G * sumEqGtMonomialDerivative G ^ p * powSubOneStructureOneLe p - sumEqGtMonomialDerivative G * derivative G ^ p * X ^ (p - 1) := by
    simp only [Curves.sub_mul_mul_sub, hA.derivativeEqDerivative, hA.sumEqEqSumEq]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    rw [map_pow, ← mul_pow, ← sub_pow_char]
    exact dvd_pow hA.dvdSubMul (Fact.out : p.Prime).ne_zero
  constructor
  · have key : C (Δ ^ p) * (Curves.sub_mul_mul_sub G q - derivative G * powSubOneStructureOneLe p * k1 +
          sumEqGtMonomialDerivative G * X ^ (p - 1) * qs) - b ^ p * c * Curves.sub_mul_mul_sub G qs -
          (Curves.sub_mul_mul_sub G R - derivative G * powSubOneStructureOneLe p * R') =
        Curves.sub_mul_mul_sub G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
          derivative G * powSubOneStructureOneLe p * (C (Δ ^ p) * k1 - b ^ p * sumEqGtMonomialDerivative G ^ p * qs - R') +
          sumEqGtMonomialDerivative G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
      simp only [subMul_sub_eq_subMul, subMul_mul_eq_subMul_mul_add_mul, hΔ, hb, hc]; ring
    rw [key]
    exact dvd_add (dvd_sub (dvd_subMul2 h₁) (dvd_mul_of_dvd_right h₂ _))
      (dvd_mul_of_dvd_right hF _)
  · convert dvd_subMul2 h₂ using 1
    simp only [subMul_sub_eq_subMul, subMul_mul_eq_subMul_mul_add_mul, hΔ, hb, x2]; ring

theorem Pred52.mul23 {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs k1 R R' : K[X][X]} (w : K[X][X]) (h : Pred52 p G b c Δ q qs k1 R R') :
    Pred52 p G b c Δ (w * q) (w * qs) (w * k1) (w * R) (w * R') := by
  constructor
  · convert dvd_mul_of_dvd_right h.1 w using 1; ring
  · convert dvd_mul_of_dvd_right h.2 w using 1; ring

theorem Pred52.add {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs k1 R R' q₂ k2 k3 R₂ R₂' : K[X][X]} (h : Pred52 p G b c Δ q qs k1 R R')
    (h₂ : Pred52 p G b c Δ q₂ k2 k3 R₂ R₂') :
    Pred52 p G b c Δ (q + q₂) (qs + k2) (k1 + k3) (R + R₂) (R' + R₂') := by
  constructor
  · convert dvd_add h.1 h₂.1 using 1; ring
  · convert dvd_add h.2 h₂.2 using 1; ring

theorem pred_one_zero_pow {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} :
    Pred52 p G b c Δ 1 0 0 (C (Δ ^ p)) 0 := by
  constructor <;> simp

end

end ExplicitBounds2.Curves
