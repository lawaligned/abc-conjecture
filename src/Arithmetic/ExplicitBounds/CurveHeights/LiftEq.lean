import Arithmetic.ExplicitBounds.CurveHeights.Value
import Arithmetic.ExplicitBounds.CurveHeights.Value2LiftOneEq
import Arithmetic.ExplicitBounds.CurveHeights.CovecOne
import Arithmetic.ExplicitBounds.CurveHeights.EvalOneLeAdd
import Arithmetic.ExplicitBounds.CurveHeights.EvalZeroEqCoeff
import Arithmetic.ExplicitBounds.AevalOneMapEqAevalOneMap

noncomputable section
namespace ExplicitBounds2.CurveHeights2.NSAevalOneEval
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

section NSAbsFinEq
variable [NumberField F]

private theorem zero_le34 (x : F) : 0 ≤ AbcStatement2.ht x := by
  unfold AbcStatement2.ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem one_eq_zero5 : AbcStatement2.ht (1 : F) = 0 := by
  unfold AbcStatement2.ht; rw [Height.logHeight₁_one, zero_div]

private theorem zero_eq_zero13 : AbcStatement2.ht (0 : F) = 0 := by
  unfold AbcStatement2.ht; rw [Height.logHeight₁_zero, zero_div]

private theorem add_le_log_add2 (x y : F) : AbcStatement2.ht (x + y) ≤
    Real.log 2 + AbcStatement2.ht x + AbcStatement2.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [show ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F by
    exact_mod_cast NumberField.totalWeight_eq_finrank F] at h
  unfold AbcStatement2.ht
  rw [show Real.log 2 = Module.finrank ℚ F * Real.log 2 / Module.finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private theorem mul_le_add4 (x y : F) : AbcStatement2.ht (x * y) ≤ AbcStatement2.ht x + AbcStatement2.ht y := by
  unfold AbcStatement2.ht
  rw [← add_div]
  gcongr
  exact Height.logHeight₁_mul_le x y

private theorem inv_eq4 (x : F) : AbcStatement2.ht x⁻¹ = AbcStatement2.ht x := by
  unfold AbcStatement2.ht; rw [Height.logHeight₁_inv]

private theorem div_le_add2 (x y : F) : AbcStatement2.ht (x / y) ≤ AbcStatement2.ht x + AbcStatement2.ht y := by
  rw [div_eq_mul_inv]
  have h := mul_le_add4 x y⁻¹
  rwa [inv_eq4] at h

private theorem log_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem le103 {n N : ℕ} (hn : n ≤ N) : AbcStatement2.ht (n : F) ≤ N := by
  have h : AbcStatement2.ht (n : F) ≤ n * Real.log 2 := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, zero_eq_zero13, le_refl]
    | succ n ih =>
      push_cast
      have h := add_le_log_add2 (n : F) 1
      rw [one_eq_zero5] at h
      have := ih (by omega)
      linarith
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h2 := log_le_one
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

private theorem zero_le_sumMem5 (H : (mvPolynomialFinSection F)[X]) : 0 ≤ sumMemSupport6 H := by
  unfold sumMemSupport6 hP3
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le34 _

private theorem div_le2 {P c : Fin 3 → F} {a : F} (hP : ∀ k, P k = a * c k) (ha : a ≠ 0)
    {i j : Fin 3} (hi : P i ≠ 0) {B : Fin 3 → ℝ} (hB : ∀ k, AbcStatement2.ht (c k) ≤ B k) {M : ℝ}
    (hM : 0 ≤ M)
    (h6 : ∀ k l, k ≠ l → B k + B l ≤ M) : AbcStatement2.ht (P j / P i) ≤ M := by
  have hci : c i ≠ 0 := by
    intro h; apply hi; rw [hP i, h, mul_zero]
  rw [hP j, hP i, mul_div_mul_left _ _ ha]
  by_cases hij : j = i
  · subst hij; rw [div_self hci, one_eq_zero5]; exact hM
  · exact (div_le_add2 _ _).trans ((add_le_add (hB j) (hB i)).trans (h6 j i hij))

end NSAbsFinEq

private theorem eval_mul_eq_pow_mul_eval {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hH : G.IsHomogeneous N)
    (a : F) (c : Fin 3 → F) : MvPolynomial.eval (fun k => a * c k) G =
        a ^ N * MvPolynomial.eval c G := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have x2 := hH.degree_eq_sum_deg_support hm
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← x2]
  ring

private theorem lift_eq2 (H : (mvPolynomialFinSection F)[X]) : lift F H = H := by
  have e : (MvPolynomial.map (algebraMap F F) : mvPolynomialFinSection F →+* mvPolynomialFinSection F) = RingHom.id _ :=
    RingHom.ext fun p => by rw [Algebra.algebraMap_self, MvPolynomial.map_id]; rfl
  simp only [lift, e, Polynomial.map_id]
theorem div_le_mul_sumMem [NumberField F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {u v : ℕ}
    (hu : u ≤ N) (fn94 : v ≤ N) (hc : MvPolynomial.eval ![(u : F), 1, (v : F)] G ≠ 0) {P : Fin 3 → F}
    (hPG : MvPolynomial.eval P G = 0) {i j : Fin 3} (hi : P i ≠ 0) :
    AbcStatement2.ht (P j / P i) ≤ 2 * sumMemSupport6 (one3 G u v) + 3 * (N + 1) ^ 2 ∨
      ∃ s t : F, value2 (one3 G u v) 1 s t = 0 ∧
        AbcStatement2.ht (P j / P i) ≤ 2 * sumMemSupport6 (one3 G u v) + 3 * (N + 1) ^ 3 * (1 + AbcStatement2.ht t) := by
  have hF : Covec 1 N (one3 G (u : F) (v : F)) := covec_one hH hc
  have h6 : 0 ≤ sumMemSupport6 (one3 G (u : F) (v : F)) := zero_le_sumMem5 _
  have hu' : AbcStatement2.ht (u : F) ≤ N := le103 hu
  have hv' : AbcStatement2.ht (v : F) ≤ N := le103 fn94
  have x2 := log_le_one
  have h8 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h9 : ∀ a b d : F, value2 (one3 G (u : F) (v : F)) a b d =
      (MvPolynomial.eval ![(u : F), 1, (v : F)] G)⁻¹ * MvPolynomial.eval
          ![a + u * b, b, d + v * b] G := by
    intro a b d
    have h := value2_lift_one_eq F G (u : F) (v : F) a b d
    simp only [lift_eq2, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  obtain ⟨x, hx0⟩ : ∃ x : F, P 0 = x + u * P 1 := ⟨P 0 - u * P 1, by ring⟩
  obtain ⟨z, hz2⟩ : ∃ z : F, P 2 = z + v * P 1 := ⟨P 2 - v * P 1, by ring⟩
  have h10 : ![x + u * P 1, P 1, z + v * P 1] = P := by
    ext k; fin_cases k <;> simp [hx0, hz2]
  by_cases hx : x = 0
  ·
    subst hx
    left
    have hM : (0 : ℝ) ≤ 2 * sumMemSupport6 (one3 G (u : F) (v : F)) + 3 * (N + 1) ^ 2 := by positivity
    by_cases hy : P 1 = 0
    · have hP0 : P 0 = 0 := by rw [hx0, hy, mul_zero, add_zero]
      have ha : P 2 ≠ 0 := by
        intro h2; apply hi; fin_cases i <;> simp [hP0, hy, h2]
      refine div_le2 (c         := ![0, 0, 1]) (a := P 2) (B := fun _ => 0) ?_ ha hi ?_ hM ?_
      · intro k; fin_cases k <;> simp [hP0, hy]
      · intro k; fin_cases k <;> simp [zero_eq_zero13, one_eq_zero5]
      · intro k l _
        show (0 : ℝ) + 0 ≤ _
        linarith
    · have h11 : value2 (one3 G (u : F) (v : F)) 0 (P 1) z = 0 := by
        rw [h9, h10, hPG, mul_zero]
      have hzy : AbcStatement2.ht (z / P 1) ≤ sumMemSupport6 (one3 G (u : F) (v : F)) + (N + 1) ^ 2 := by
        by_cases hz : z = 0
        · rw [hz, zero_div, zero_eq_zero13]; positivity
        · rw [← inv_div, inv_eq4]
          exact div_le_sumMem_add hF hz h11
      have h2 : AbcStatement2.ht (z / P 1 + v) ≤ 1 + (sumMemSupport6 (one3 G (u : F) (v : F)) + (N + 1) ^ 2) + N := by
        have := add_le_log_add2 (z / P 1) (v : F)
        linarith
      refine div_le2 (c := ![(u : F), 1, z / P 1 + v]) (a := P 1)
        (B := ![(N : ℝ), 0, 1 + (sumMemSupport6 (one3 G (u : F) (v : F)) + (N + 1) ^ 2) + N]) ?_ hy hi ?_ hM ?_
      · intro k; fin_cases k
        · simp [hx0, mul_comm]
        · simp
        · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2]
          field_simp
      · intro k; fin_cases k
        · simpa using hu'
        · simp [one_eq_zero5]
        · simpa using h2
      · have hsq : 2 * (N : ℝ) + 1 ≤ (N + 1) ^ 2 := by nlinarith
        intro k l h14
        fin_cases k <;> fin_cases l <;> simp at h14 ⊢ <;> nlinarith
  ·
    right
    have hN : N ≠ 0 := by
      rintro rfl
      have h0 : G.totalDegree = 0 := Nat.le_zero.mp hH.totalDegree_le
      have hC : G = MvPolynomial.C (G.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      apply hc
      rw [hC, MvPolynomial.eval_C]
      rw [hC, MvPolynomial.eval_C] at hPG
      exact hPG
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    set s := P 1 / x with hs
    set t := z / x with ht
    have hPc : ∀ k, P k = x * ![1 + u * s, s, t + v * s] k := by
      intro k; fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hx0, hs]
        field_simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hs]
        field_simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val, hz2, hs, ht]
        field_simp
    have hst : value2 (one3 G (u : F) (v : F)) 1 s t = 0 := by
      rw [h9]
      have h := eval_mul_eq_pow_mul_eval hH x ![1 + u * s, s, t + v * s]
      rw [show (fun k => x * ![1 + u * s, s, t + v * s] k) = P from (funext hPc).symm, hPG] at h
      have h' : MvPolynomial.eval ![1 + u * s, s, t + v * s] G = 0 := by
        rcases mul_eq_zero.mp h.symm with h1 | h1
        · exact absurd (pow_eq_zero_iff hN |>.mp h1) hx
        · exact h1
      rw [h', mul_zero]
    refine ⟨s, t, hst, ?_⟩
    have x3 := le_add_one_mul_add hF hst
    have x4 := zero_le34 t
    have hsn := zero_le34 s
    have h0 : AbcStatement2.ht (1 + u * s) ≤ 1 + N + AbcStatement2.ht s := by
      have h1 := add_le_log_add2 (1 : F) (u * s)
      have h2 := mul_le_add4 (u : F) s
      rw [one_eq_zero5] at h1
      linarith
    have h2 : AbcStatement2.ht (t + v * s) ≤ 1 + N + AbcStatement2.ht t + AbcStatement2.ht s := by
      have h1 := add_le_log_add2 t (v * s)
      have h2 := mul_le_add4 (v : F) s
      linarith
    have h15 : (1 : ℝ) ≤ (N + 1) ^ 3 := by nlinarith
    have h16 : 2 * ((N : ℝ) + 1) + 2 * (N + 1) ^ 2 ≤ 3 * (N + 1) ^ 3 := by nlinarith
    have hmt : AbcStatement2.ht t ≤ (N + 1) ^ 3 * AbcStatement2.ht t := by nlinarith
    have hM : (0 : ℝ) ≤ 2 * sumMemSupport6 (one3 G (u : F) (v : F)) + 3 * (N + 1) ^ 3 * (1 + AbcStatement2.ht t) := by
      have : (0 : ℝ) ≤ 3 * (N + 1) ^ 3 * (1 + AbcStatement2.ht t) :=
          mul_nonneg (by positivity) (by linarith)
      linarith
    refine div_le2 hPc hx hi
      (B := ![1 + N + AbcStatement2.ht s, AbcStatement2.ht s, 1 + N + AbcStatement2.ht t + AbcStatement2.ht s]) ?_ hM ?_
    · intro k; fin_cases k
      · simpa using h0
      · exact le_rfl
      · simpa using h2
    · intro k l h14
      fin_cases k <;> fin_cases l <;> simp at h14 ⊢ <;> nlinarith

end ExplicitBounds2.CurveHeights2.NSAevalOneEval
