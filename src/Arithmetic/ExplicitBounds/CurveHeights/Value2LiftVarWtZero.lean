import Arithmetic.ExplicitBounds.CurveHeights.Value

noncomputable section
namespace ExplicitBounds2.CurveHeights2.NSAevalOneEval
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

private theorem varWt_coeff_eq_pderiv_coeff2 (i : Fin 2) (G : (mvPolynomialFinSection F)[X]) (n : ℕ) :
    (varWt i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  by_cases h : G.coeff n = 0 <;> simp [varWt, Polynomial.coeff_monomial, h]

private theorem varWt_add_eq_varWt (i : Fin 2) (G H : (mvPolynomialFinSection F)[X]) : varWt i (G + H) = varWt i G + varWt i H := by
  ext1 n
  simp [varWt_coeff_eq_pderiv_coeff2]

private theorem varWt_mul_eq_varWt_mul_add_mul (i : Fin 2) (G H : (mvPolynomialFinSection F)[X]) : varWt i (G * H) = varWt i G * H + G * varWt i H := by
  ext1 n
  simp only [varWt_coeff_eq_pderiv_coeff2, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum, Derivation.leibniz,
      smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem varWt_eq_pderiv (i : Fin 2) (a : mvPolynomialFinSection F) : varWt i (Polynomial.C a) =
    Polynomial.C (MvPolynomial.pderiv i a) := by
  ext1 n
  by_cases hn : n = 0 <;> simp [varWt_coeff_eq_pderiv_coeff2, Polynomial.coeff_C, hn]

private theorem varWt_mvPolynomial_eq_zero (i : Fin 2) : varWt i (Polynomial.X : (mvPolynomialFinSection F)[X]) = 0 := by
  ext1 n
  by_cases hn : n = 1 <;> simp [varWt_coeff_eq_pderiv_coeff2, Polynomial.coeff_X, hn, eq_comm]

private theorem eq26 (u v : F) (δ : (mvPolynomialFinSection F)[X] → (mvPolynomialFinSection F)[X]) (h6 : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hC : ∀ c : F, δ (Polynomial.C (MvPolynomial.C c)) = 0)
    (Q : MvPolynomial (Fin 3) F) :
    δ (fn282 u v Q) =
      ∑ j, fn282 u v (MvPolynomial.pderiv j Q) * δ (fn282 u v (MvPolynomial.X j)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => simp only [map_add, h6, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, hmul, hp]
    fin_cases n <;>
      simp [Fin.sum_univ_three, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

private theorem zero_eq_zero_add (u v : F) :
    fn282 u v (MvPolynomial.X 0) =
      Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X := by
  simp [fn282]

private theorem one_eq4 (u v : F) : fn282 u v (MvPolynomial.X 1) = Polynomial.X := by
  simp [fn282]

private theorem eq_one_add_mul (u v : F) :
    fn282 u v (MvPolynomial.X 2) =
      Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X := by
  simp [fn282]

private theorem varWt_zero_eq_pderiv (u v : F) (Q : MvPolynomial (Fin 3) F) :
    varWt 0 (fn282 u v Q) = fn282 u v (MvPolynomial.pderiv 0 Q) := by
  rw [eq26 u v (varWt 0) (varWt_add_eq_varWt 0) (varWt_mul_eq_varWt_mul_add_mul 0) (fun c => by simp [varWt_eq_pderiv]),
    Fin.sum_univ_three, zero_eq_zero_add, one_eq4, eq_one_add_mul]
  simp [varWt_add_eq_varWt, varWt_mul_eq_varWt_mul_add_mul, varWt_eq_pderiv, varWt_mvPolynomial_eq_zero, MvPolynomial.pderiv_X]

private theorem varWt_one_eq_pderiv (u v : F) (Q : MvPolynomial (Fin 3) F) :
    varWt 1 (fn282 u v Q) = fn282 u v (MvPolynomial.pderiv 2 Q) := by
  rw [eq26 u v (varWt 1) (varWt_add_eq_varWt 1) (varWt_mul_eq_varWt_mul_add_mul 1) (fun c => by simp [varWt_eq_pderiv]),
    Fin.sum_univ_three, zero_eq_zero_add, one_eq4, eq_one_add_mul]
  simp [varWt_add_eq_varWt, varWt_mul_eq_varWt_mul_add_mul, varWt_eq_pderiv, varWt_mvPolynomial_eq_zero, MvPolynomial.pderiv_X]

private theorem derivative_eq_mul_pderiv (u v : F) (Q : MvPolynomial (Fin 3) F) :
    derivative (fn282 u v Q) = Polynomial.C (MvPolynomial.C u) * fn282 u v
        (MvPolynomial.pderiv 0 Q) +
      fn282 u v (MvPolynomial.pderiv 1 Q) + Polynomial.C (MvPolynomial.C v) * fn282 u v
          (MvPolynomial.pderiv 2 Q) := by
  rw [eq26 u v derivative (fun a b => derivative_add) (fun a b => derivative_mul)
      (fun c => derivative_C),
    Fin.sum_univ_three, zero_eq_zero_add, one_eq4, eq_one_add_mul]
  simp
  ring

private theorem value2_lift_eq_aeval (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    value2 (lift L (fn282 u v P)) x y z =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  unfold value2 lift
  induction P using MvPolynomial.induction_on with
  | C a => simp [fn282, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [fn282]

private theorem value2_lift_mul_eq_algebraMap_mul_value2 (L : Type) [Field L] [Algebra F L] (k : F) (H : (mvPolynomialFinSection F)[X])
    (x y z : L) :
    value2 (lift L (Polynomial.C (MvPolynomial.C k) * H)) x y z =
        algebraMap F L k * value2 (lift L H) x y z := by
  unfold value2 lift
  simp [Polynomial.map_mul, Polynomial.eval₂_mul]

private theorem value2_lift_add_eq (L : Type) [Field L] [Algebra F L] (A B : (mvPolynomialFinSection F)[X]) (x y z : L) :
    value2 (lift L (A + B)) x y z = value2 (lift L A) x y z + value2 (lift L B) x y z := by
  unfold value2 lift
  simp [Polynomial.map_add, Polynomial.eval₂_add]

theorem value2_lift_varWt_zero {N : ℕ} {G : MvPolynomial (Fin 3) F} (hS : Smooth2 N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) {x y z : AlgebraicClosure F}
    (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    value2 (lift _ (varWt 0 (one3 G u v))) x y z ≠ 0 ∨ value2 (lift _ (varWt 1 (one3 G u v))) x y z ≠ 0 ∨
      value2 (lift _ (derivative (one3 G u v))) x y z ≠ 0 := by
  obtain ⟨P, x2⟩ : ∃ P : Fin 3 → AlgebraicClosure F,
      P = ![x + algebraMap F _ u * y, y, z + algebraMap F _ v * y] := ⟨_, rfl⟩
  have hk : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G)⁻¹ ≠ 0 := by
    rw [map_inv₀]
    exact inv_ne_zero ((_root_.map_ne_zero _).2 hc)
  have h6 : ∀ i : Fin 2, varWt i (one3 G u v) =
      Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * varWt i (fn282 u v G) := by
    intro i
    rw [one3, varWt_mul_eq_varWt_mul_add_mul, varWt_eq_pderiv, MvPolynomial.pderiv_C]
    simp
  have hP : P ≠ 0 := by
    intro h
    have hy : y = 0 := by simpa [x2] using congrFun h 1
    have hx : x = 0 := by simpa [x2, hy] using congrFun h 0
    have hz : z = 0 := by simpa [x2, hy] using congrFun h 2
    rcases hp with hp | hp | hp
    exacts [hp hx, hp hy, hp hz]
  obtain ⟨i, hi⟩ := hS.2 P hP
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hi
  by_contra h8
  simp only [not_or, not_not] at h8
  obtain ⟨e0, e1, e2⟩ := h8
  rw [h6, value2_lift_mul_eq_algebraMap_mul_value2, varWt_zero_eq_pderiv, value2_lift_eq_aeval, ← x2, mul_eq_zero,
      or_iff_right hk] at e0
  rw [h6, value2_lift_mul_eq_algebraMap_mul_value2, varWt_one_eq_pderiv, value2_lift_eq_aeval, ← x2, mul_eq_zero,
      or_iff_right hk] at e1
  rw [one3, derivative_mul, derivative_C, zero_mul, zero_add, value2_lift_mul_eq_algebraMap_mul_value2, derivative_eq_mul_pderiv,
    value2_lift_add_eq, value2_lift_add_eq, value2_lift_mul_eq_algebraMap_mul_value2, value2_lift_mul_eq_algebraMap_mul_value2, value2_lift_eq_aeval,
        value2_lift_eq_aeval,
    value2_lift_eq_aeval, ← x2, mul_eq_zero, or_iff_right hk, e0, e1] at e2
  simp only [mul_zero, add_zero, zero_add] at e2
  have h9 : ∀ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j G) = 0 := by
    intro j
    fin_cases j
    exacts [e0, e2, e1]
  exact hi (h9 i)

end ExplicitBounds2.CurveHeights2.NSAevalOneEval
