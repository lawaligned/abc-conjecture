module

public import Arithmetic.CoreLib.ProjLine.IntegralIn

@[expose] public section

open Polynomial Matrix
open scoped BigOperators
noncomputable section
namespace CoreLib.ProjLine.NSBinaryMonomialsMul
variable {A : Type} [CommRing A]

def fn181 (e : ℕ) (f : A[X]) : Fin e → A := fun i => f.coeff i

theorem sum_fin_coeff_mul {f : A[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ i : Fin e, C (f.coeff i) * X ^ (i : ℕ) = f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast not_lt.1 h))).symm

theorem mul_degree_lt_add {q f : A[X]} {m e : ℕ} (hq : q.natDegree ≤ m) (hf : f.degree < e) :
    (q * f).degree < (e + m : ℕ) := by
  refine (degree_mul_le q f).trans_lt ?_
  rw [Nat.cast_add, add_comm (e : WithBot ℕ)]
  exact (add_le_add_left (degree_le_of_natDegree_le hq) _).trans_lt (WithBot.add_lt_add_left (by simp) hf)

theorem pow_degree_lt2 {e : ℕ} (i : Fin e) : (X ^ (i : ℕ) : A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.2)

theorem mulMatrix_mul_eq_mul (q : A[X]) {f : A[X]} {e : ℕ} (hf : f.degree < e) (e' : ℕ) :
    mulMatrix q e e' *ᵥ fn181 e f = fn181 e' (q * f) := by
  funext r
  conv_rhs => rw [← sum_fin_coeff_mul hf]
  simp only [mulVec, dotProduct, mulMatrix, fn181, Finset.mul_sum, finsetSum_coeff, mul_left_comm q, coeff_C_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem linFactor_natDegree_le_one (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : (linFactor g i).natDegree ≤ 1 := natDegree_linear_le

theorem linFactor_pow_natDegree_le (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) : (linFactor g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (linFactor_natDegree_le_one g i)

theorem linFactor_zero_pow_mul_linFactor_one_pow (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (j : Fin e) :
    (linFactor g 0 ^ (j : ℕ) * linFactor g 1 ^ (e - 1 - j)).degree < e := by
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
  have h₀ := linFactor_pow_natDegree_le g 0 j
  have h₁ := linFactor_pow_natDegree_le g 1 (e - 1 - j)
  omega

theorem degree_lt_and_eq {e : ℕ} (x : Fin e → A) : ∃ f : A[X], f.degree < e ∧ x = fn181 e f := by
  refine ⟨∑ i, C (x i) * X ^ (i : ℕ), ?_, funext fun i => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 i.2)
  · simp [fn181, Fin.val_inj]

theorem eq142 {e : ℕ} {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e)
    (h : fn181 e f = fn181 e f') : f = f' := by
  rw [← sum_fin_coeff_mul hf, ← sum_fin_coeff_mul hf']
  exact Finset.sum_congr rfl fun i _ => congrArg (C · * _) (congrFun h i)

def val (p : A × A) (d : ℕ) (f : A[X]) : A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)

theorem eq_sum_fin_add (p : A × A) (d : ℕ) (f : A[X]) :
    val p d f = ∑ i : Fin (d + 1), p.1 ^ (i : ℕ) * p.2 ^ (d - i) * f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * f.coeff i), val, homogenize, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, mul_comm]

theorem mul_eq_mul5 (p : A × A) {f f' : A[X]} {d d' : ℕ} (h : f.natDegree ≤ d) (h' : f'.natDegree ≤ d') :
    val p (d + d') (f * f') = val p d f * val p d' f' := by
  rw [val, homogenize_mul _ _ h h', map_mul, val, val]

theorem one_linFactor_eq_zero (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    val p 1 (linFactor g i) = g i 0 * p.1 + g i 1 * p.2 := by
  simp [eq_sum_fin_add, linFactor, coeff_X, coeff_C]
  ring

theorem linFactor_pow_eq_zero (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val p n (linFactor g i ^ n) = (g i 0 * p.1 + g i 1 * p.2) ^ n := by
  induction n with
  | zero => simp [eq_sum_fin_add]
  | succ n ih => rw [pow_succ, mul_eq_mul5 p (linFactor_pow_natDegree_le g i n) (linFactor_natDegree_le_one g i), ih, one_linFactor_eq_zero, pow_succ]

theorem linFactor_map_eq_linFactor {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    (linFactor g i).map φ = linFactor (g.map φ) i := by
  simp [linFactor]

theorem linFactor_map_eq_linFactor_map {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (linFactorZeroPow g e).map φ = linFactorZeroPow (g.map φ) e := by
  ext i j
  simp only [Matrix.map_apply, linFactorZeroPow, ← linFactor_map_eq_linFactor, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map]

theorem binaryMonomials_mul_linFactor_eq (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : binaryMonomials p e * linFactorZeroPow γ e =
    binaryMonomials (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  have h := mul_eq_mul5 p (linFactor_pow_natDegree_le γ 0 j) (linFactor_pow_natDegree_le γ 1 (d - j))
  rw [linFactor_pow_eq_zero, linFactor_pow_eq_zero, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2), eq_sum_fin_add] at h
  exact h

theorem linFactor_mul_eq_sum (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (y : Fin e → A) :
    linFactorZeroPow g e *ᵥ y = fn181 e (∑ j, C (y j) * (linFactor g 0 ^ (j : ℕ) * linFactor g 1 ^ (e - 1 - j))) := by
  funext i
  simp only [mulVec, dotProduct, linFactorZeroPow, fn181, finsetSum_coeff, coeff_C_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem linFactor_mul_eq_zero (g γ : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    linFactor (g * γ) i = C (g i 0) * linFactor γ 0 + C (g i 1) * linFactor γ 1 := by
  simp only [linFactor, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  ring

theorem linFactor_mul_eq_linFactor_mul_linFactor (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : linFactorZeroPow (g * γ) e = linFactorZeroPow γ e * linFactorZeroPow g e := by
  ext i j
  have h := congrFun₂ (binaryMonomials_mul_linFactor_eq (g.map C) (linFactor γ 0, linFactor γ 1) e) () j
  simp only [← linFactor_map_eq_linFactor_map, binaryMonomials, Matrix.mul_apply, Matrix.map_apply, ← linFactor_mul_eq_zero] at h
  rw [linFactorZeroPow, ← h, finsetSum_coeff, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => coeff_mul_C _ _ _

theorem linFactor_one_matrix_fin_eq_one (e : ℕ) : linFactorZeroPow (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [linFactorZeroPow, linFactor, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem linFactor_det_ne_zero {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    (linFactorZeroPow g e).det ≠ 0 := by
  have h := congrArg det (linFactor_mul_eq_linFactor_mul_linFactor g g⁻¹ e)
  rw [Matrix.mul_nonsing_inv g hg.isUnit, linFactor_one_matrix_fin_eq_one, det_one, det_mul] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

end CoreLib.ProjLine.NSBinaryMonomialsMul
