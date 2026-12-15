import Arithmetic.DimCount.Holds

open scoped ENNReal

namespace Arithmetic2.DimCount

theorem div_lt_one2 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) : div2 p m T < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem sum_cons_of_sum_eq {n : ℕ} (F : (Fin (n + 1) → ℕ) → ℝ≥0∞) :
    ∑' α, F α = ∑' β : Fin n → ℕ, ∑' a : ℕ, F (Fin.cons a β) := by
  rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, ENNReal.tsum_prod']
  exact ENNReal.tsum_comm

theorem prod_eq_prod_sum (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, f v (a v) = ∏ v, ∑' k, f v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_cons_of_sum_eq]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ih (fun j => f j.succ)]

theorem pow_sum_mul_eq {n : ℕ} (y : ℝ≥0∞) (c : Fin n → ℕ) :
    ∑' β : Fin n → ℕ, y ^ (∑ j, c j * β j) = ∏ j, (1 - y ^ c j)⁻¹ := by
  simp_rw [← Finset.prod_pow_eq_pow_sum, pow_mul]
  rw [prod_eq_prod_sum n fun j k => (y ^ c j) ^ k]
  simp_rw [ENNReal.tsum_geometric]

end Arithmetic2.DimCount
