import Arithmetic.DimCount.Holds

open scoped ENNReal

namespace Arithmetic2.DimCount

private theorem exp_sub_mul_one {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) * (1 - Real.exp (-x))⁻¹ ≤ 1 / x := by
  have hpos : 0 < 1 - Real.exp (-x) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx))
  have hle : (x + 1) * Real.exp (-x) ≤ 1 := by
    calc (x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← div_eq_mul_inv, div_le_div_iff₀ hpos hx]
  linarith

private theorem one_sub_exp_sub {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 / x + 1 := by
  have hpos : 0 < 1 - Real.exp (-x) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx))
  have h : (1 - Real.exp (-x))⁻¹ = Real.exp (-x) * (1 - Real.exp (-x))⁻¹ + 1 := by
    field_simp
    ring
  rw [h]
  exact add_le_add (exp_sub_mul_one hx) le_rfl

private theorem exp_sub_one_div (t : ℝ) (n : ℕ) :
    Real.exp (-1 / t) ^ n = Real.exp (-(n : ℝ) / t) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private theorem sum_div_pow_mul (p m D i a : ℕ) {T : ℝ} (hT : 0 < T) (hp : 0 < p) :
    ∑' s : ℕ, div2 p m T ^ (D * p ^ m + (a + 1) * (i * p ^ m + s)) ≤
      ENNReal.ofReal (Real.exp (-D / T) *
        (T * p ^ m * (Real.exp (-i / T) ^ (a + 1) / (a + 1)) + Real.exp (-i / T) ^ (a + 1))) := by
  set y := Real.exp (-1 / (T * p ^ m)) with hy
  have h6 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 hp) m
  have h8 : 0 < T * (p : ℝ) ^ m := mul_pos hT h6
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hy1 : y ^ (a + 1) < 1 := by
    rw [hy, exp_sub_one_div]
    exact Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by push_cast; linarith) h8)
  have hsum := (hasSum_geometric_of_lt_one (pow_nonneg hy0 (a + 1)) hy1).mul_left
    (y ^ (D * p ^ m + (a + 1) * (i * p ^ m)))
  have arg18 : ∀ s : ℕ, div2 p m T ^ (D * p ^ m + (a + 1) * (i * p ^ m + s)) =
      ENNReal.ofReal (y ^ (D * p ^ m + (a + 1) * (i * p ^ m)) * (y ^ (a + 1)) ^ s) := by
    intro s
    rw [show div2 p m T = ENNReal.ofReal y from rfl, ← ENNReal.ofReal_pow hy0, ← pow_mul,
      ← pow_add]
    congr 2
    ring
  simp_rw [arg18]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun s => mul_nonneg (pow_nonneg hy0 _) (pow_nonneg (pow_nonneg hy0 _) s)) hsum.summable,
    hsum.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have h9 : y ^ (D * p ^ m + (a + 1) * (i * p ^ m)) =
      Real.exp (-D / T) * Real.exp (-i / T) ^ (a + 1) := by
    rw [hy, exp_sub_one_div, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hinv : (1 - y ^ (a + 1))⁻¹ ≤ T * p ^ m / ((a : ℝ) + 1) + 1 := by
    have hx : 0 < ((a : ℝ) + 1) / (T * p ^ m) := div_pos (by positivity) h8
    have h := one_sub_exp_sub hx
    rw [one_div_div] at h
    rw [hy, exp_sub_one_div]
    convert h using 4
    push_cast
    ring
  calc y ^ (D * p ^ m + (a + 1) * (i * p ^ m)) * (1 - y ^ (a + 1))⁻¹
      ≤ y ^ (D * p ^ m + (a + 1) * (i * p ^ m)) * (T * p ^ m / ((a : ℝ) + 1) + 1) :=
        mul_le_mul_of_nonneg_left hinv (pow_nonneg hy0 _)
    _ = _ := by rw [h9]; ring

private theorem sum_ofReal_exp_sub (p m D i : ℕ) {T : ℝ} (hT : 0 < T) (hp : 1 ≤ p)
    (hi : 1 ≤ i) :
    ∑' a : ℕ, ENNReal.ofReal (Real.exp (-D / T) *
        (T * p ^ m * (Real.exp (-i / T) ^ (a + 1) / (a + 1)) + Real.exp (-i / T) ^ (a + 1))) ≤
      ENNReal.ofReal
        (p ^ m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)) := by
  have hi' : (0 : ℝ) < i := Nat.cast_pos.2 hi
  have h8 : Real.exp (-i / T) * (1 - Real.exp (-i / T))⁻¹ ≤ T / i := by
    rw [neg_div]
    exact (exp_sub_mul_one (div_pos hi' hT)).trans_eq (one_div_div _ _)
  set w := Real.exp (-i / T)
  set E := Real.exp (-D / T)
  have h9 : 0 ≤ E := (Real.exp_pos _).le
  have hw0 : 0 ≤ w := (Real.exp_pos _).le
  have hw1 : w < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_lt_zero.2 hi') hT)
  have h6 : (0 : ℝ) ≤ (p : ℝ) ^ m := pow_nonneg (Nat.cast_nonneg p) m
  have habs : |w| < 1 := by rwa [abs_of_nonneg hw0]
  have hs := (((Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left (T * p ^ m)).add
    ((hasSum_geometric_of_lt_one hw0 hw1).mul_left w)).mul_left E
  have hs' : HasSum (fun a : ℕ => E * (T * p ^ m * (w ^ (a + 1) / (a + 1)) + w ^ (a + 1)))
      (E * (T * p ^ m * -Real.log (1 - w) + w * (1 - w)⁻¹)) := by
    convert hs using 1
    funext a
    ring
  have h10 : ∀ a : ℕ, 0 ≤ E * (T * p ^ m * (w ^ (a + 1) / (a + 1)) + w ^ (a + 1)) :=
    fun a => mul_nonneg h9 (add_nonneg (mul_nonneg (mul_nonneg hT.le h6)
      (div_nonneg (pow_nonneg hw0 _) (by positivity))) (pow_nonneg hw0 _))
  rw [← ENNReal.ofReal_tsum_of_nonneg h10 hs'.summable, hs'.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have hle : T / i ≤ p ^ m * (T / i) :=
    le_mul_of_one_le_left (div_nonneg hT.le hi'.le) (one_le_pow₀ (by exact_mod_cast hp))
  calc E * (T * p ^ m * -Real.log (1 - w) + w * (1 - w)⁻¹)
      = E * (T * p ^ m * -Real.log (1 - w)) + E * (w * (1 - w)⁻¹) := by ring
    _ ≤ E * (T * p ^ m * -Real.log (1 - w)) + E * (p ^ m * (T / i)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (h8.trans hle) h9)
    _ = _ := by ring

theorem leImp8 : LeImpImpLeImpDefLeImp := by
  intro tail p m D i T hp hT hm hi
  have hp0 : 0 < p := by omega
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod']
  have h8 : ENNReal.ofReal (p ^ m * mulExpSub m D i T) = m * ENNReal.ofReal
      (p ^ m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)) := by
    rw [mulExpSub, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  calc _ ≤ ∑' a : ℕ, ∑' s : ℕ,
          (m : ℝ≥0∞) * div2 p m T ^ (D * p ^ m + (a + 1) * (i * p ^ m + s)) * fn20 p m T :=
        ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun s => tail p m _ T hp hT hm
    _ = (m * fn20 p m T) *
          ∑' a : ℕ, ∑' s : ℕ, div2 p m T ^ (D * p ^ m + (a + 1) * (i * p ^ m + s)) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext a
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext s
        ring
    _ ≤ (m * fn20 p m T) * ∑' a : ℕ, ENNReal.ofReal (Real.exp (-D / T) *
          (T * p ^ m * (Real.exp (-i / T) ^ (a + 1) / (a + 1)) + Real.exp (-i / T) ^ (a + 1))) :=
        mul_le_mul' le_rfl
          (ENNReal.tsum_le_tsum fun a => sum_div_pow_mul p m D i a hT hp0)
    _ ≤ (m * fn20 p m T) * ENNReal.ofReal
          (p ^ m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)) :=
        mul_le_mul' le_rfl (sum_ofReal_exp_sub p m D i hT (by omega) hi)
    _ = _ := by rw [h8]; ring

end Arithmetic2.DimCount
