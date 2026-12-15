import Arithmetic.DimCount.SumConsOfSumEq
import Support.NSAux.Struct.TotalOfEqGtTrue

open scoped ENNReal
open Finset

namespace Arithmetic2.DimCount

theorem one_sub_inv_eq {r : ℝ≥0∞} (hr : r < 1) :
    (1 - r)⁻¹ = ENNReal.ofReal (1 - r.toReal)⁻¹ := by
  simpa using NSAux32.Struct20.one_sub_pow_inv hr one_pos

theorem ofReal_toReal_div_one {r : ℝ≥0∞} (hr : r < 1) :
    ENNReal.ofReal (r.toReal / (1 - r.toReal)) = r * (1 - r)⁻¹ := by
  rw [one_sub_inv_eq hr, div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_lt hr)]

theorem sum_ge_zero_mul {r : ℝ≥0∞} (hr : r < 1) :
    ∑' k : ℕ, (k : ℝ≥0∞) * r ^ k = r * (1 - r)⁻¹ * (1 - r)⁻¹ := by
  have h6 : r ≠ ⊤ := ne_top_of_lt hr
  have h0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have h1 : r.toReal < 1 := NSAux32.Struct20.toReal_lt_one hr
  have hn : ‖r.toReal‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hs : Summable (fun k : ℕ => (k : ℝ) * r.toReal ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have arg18 : ∀ k : ℕ, (k : ℝ≥0∞) * r ^ k = ENNReal.ofReal ((k : ℝ) * r.toReal ^ k) := by
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h0,
      ENNReal.ofReal_toReal h6]
  simp_rw [arg18]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    tsum_coe_mul_geometric_of_norm_lt_one hn, one_sub_inv_eq hr,
    ← ENNReal.ofReal_toReal h6, ENNReal.toReal_ofReal h0,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

theorem ge_zero_mul_prod {n : ℕ} (r : Fin n → ℝ≥0∞) (hr : ∀ v, r v < 1) (j : Fin n) :
    ∑' a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v = r j * (1 - r j)⁻¹ * ∏ v, (1 - r v)⁻¹ := by
  have h : ∀ a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v =
      ∏ v, (if v = j then (a v : ℝ≥0∞) else 1) * r v ^ a v := by
    intro a
    rw [prod_mul_distrib, prod_ite_eq' univ j]
    simp
  simp_rw [h]
  rw [prod_eq_prod_sum n (fun v k => (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k)]
  have h2 : ∀ v, ∑' k : ℕ, (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k =
      (if v = j then r j * (1 - r j)⁻¹ else 1) * (1 - r v)⁻¹ := by
    intro v
    by_cases fn94 : v = j
    · subst fn94
      simp [sum_ge_zero_mul (hr v)]
    · simp [fn94, ENNReal.tsum_geometric]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_ite_eq' univ j]
  simp

theorem one_div_sub_one {x : ℝ} (hx : 0 < x) :
    1 / x - 1 ≤ Real.exp (-x) / (1 - Real.exp (-x)) := by
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h := Real.add_one_le_exp (-x)
  rw [div_sub_one hx.ne', div_le_div_iff₀ hx (by linarith)]
  linarith

theorem sum_mem_range_pow_add_one_le {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ j ∈ range m, p ^ (j + 1) ≤ 2 * p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ p ^ m)]

private noncomputable def divPowAddOneMul (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ≥0∞ :=
  div2 p m T ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1))

private noncomputable def powAddOneMulDivPow (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ :=
  (p : ℝ) ^ ((j : ℕ) + 1) * ((divPowAddOneMul p m T j).toReal / (1 - (divPowAddOneMul p m T j).toReal))

private theorem divPow_lt_one {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    divPowAddOneMul p m T j < 1 :=
  pow_lt_one₀ zero_le (div_lt_one2 hp hT)
    (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)).ne'

private theorem eq_prod_one_sub (p m : ℕ) (T : ℝ) :
    fn20 p m T = ∏ j, (1 - divPowAddOneMul p m T j)⁻¹ :=
  pow_sum_mul_eq _ fun j => ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)

private theorem aux_ge_zero_mul {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    ∑' α : Fin m → ℕ, (aux33 p α : ℝ≥0∞) * div2 p m T ^ fn75 p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) *
        (divPowAddOneMul p m T j * (1 - divPowAddOneMul p m T j)⁻¹) *
        ∏ v, (1 - divPowAddOneMul p m T v)⁻¹ := by
  have h6 : ∀ α : Fin m → ℕ, div2 p m T ^ fn75 p α = ∏ j, divPowAddOneMul p m T j ^ α j := by
    intro α
    simp only [fn75, divPowAddOneMul, ← pow_mul, prod_pow_eq_pow_sum]
  have h8 : ∀ α : Fin m → ℕ, (aux33 p α : ℝ≥0∞) * div2 p m T ^ fn75 p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) * ((α j : ℝ≥0∞) * ∏ v, divPowAddOneMul p m T v ^ α v) := by
    intro α
    rw [h6, aux33, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [h8]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.tsum_mul_left, ge_zero_mul_prod _ (divPow_lt_one hp hT) j]
  ring

private theorem zero_le_powAdd {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    0 ≤ powAddOneMulDivPow p m T j :=
  mul_nonneg (by positivity) (div_nonneg ENNReal.toReal_nonneg
    (sub_nonneg.2 (NSAux32.Struct20.toReal_lt_one (divPow_lt_one hp hT j)).le))

private theorem divPow_toReal_eq_exp (p m : ℕ) (T : ℝ) (j : Fin m) :
    (divPowAddOneMul p m T j).toReal =
      Real.exp (-((((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m))) := by
  simp only [divPowAddOneMul, div2, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem mul_pow_div_add {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1) ≤ powAddOneMulDivPow p m T j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hx0 : 0 < (((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m) := by positivity
  have h := mul_le_mul_of_nonneg_left (one_div_sub_one hx0)
    (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ ((j : ℕ) + 1))
  rw [powAddOneMulDivPow, divPow_toReal_eq_exp]
  refine le_of_eq_of_le ?_ h
  field_simp

private theorem pow_mul_harmonic_sub {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    p ^ m * (T * (harmonic m : ℝ) - 2) ≤ ∑ j, powAddOneMulDivPow p m T j := by
  have h6 := sum_le_sum fun (j : Fin m) (_ : j ∈ univ) => mul_pow_div_add hp hT j
  have hrange : ∑ j : Fin m, (T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1)) =
      ∑ i ∈ range m, (T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) :=
    Fin.sum_univ_eq_sum_range (fun i => T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) m
  have h8 : ∑ i ∈ range m, T * (p : ℝ) ^ m / ((i : ℝ) + 1) = T * p ^ m * harmonic m := by
    simp [harmonic, mul_sum, div_eq_mul_inv]
  have x2 := sum_mem_range_pow_add_one_le (show (2 : ℝ) ≤ p by exact_mod_cast hp) m
  rw [hrange, sum_sub_distrib, h8] at h6
  linarith

theorem leImp11 : LeImpZero6 := by
  intro p m T hp hT
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨?_, ?_, ∑ j, powAddOneMulDivPow p m T j, sum_nonneg fun j _ => zero_le_powAdd hp hT j,
    pow_mul_harmonic_sub hp hT, ?_⟩
  · rw [eq_prod_one_sub]
    exact prod_ne_zero_iff.2 fun j _ => by simp
  · rw [eq_prod_one_sub]
    exact ENNReal.prod_ne_top fun j _ =>
      ENNReal.inv_ne_top.2 (tsub_pos_of_lt (divPow_lt_one hp hT j)).ne'
  · rw [aux_ge_zero_mul hp hT, eq_prod_one_sub,
      ENNReal.ofReal_sum_of_nonneg fun j _ => zero_le_powAdd hp hT j, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [powAddOneMulDivPow, ENNReal.ofReal_mul (by positivity),
      ofReal_toReal_div_one (divPow_lt_one hp hT j), ENNReal.ofReal_pow hp0.le,
      ENNReal.ofReal_natCast]

end Arithmetic2.DimCount
