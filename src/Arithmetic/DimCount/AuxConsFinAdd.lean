import Arithmetic.DimCount.SumConsOfSumEq
import Support.NSAux.Struct.TotalOfEqGtTrue

open scoped ENNReal

namespace Arithmetic2.DimCount

private theorem sum_lt_mul_add {y : ℝ≥0∞} (hy : y ≤ 1) {p : ℕ} (hp : 0 < p) (g K : ℕ) :
    ∑' a : ℕ, (if g < p * a + K then y ^ (p * a) else 0) ≤ y ^ (g - K) * ∑' a : ℕ, y ^ (p * a) := by
  have hex : ∃ a, g < p * a + K := ⟨g + 1, by nlinarith⟩
  have hspec : g < p * Nat.find hex + K := Nat.find_spec hex
  have hsupp : (Function.support fun a : ℕ => if g < p * a + K then y ^ (p * a) else 0) ⊆
      Set.range (· + Nat.find hex) := by
    intro a ha
    have hga : g < p * a + K := by
      by_contra h
      exact ha (by simp [h])
    exact ⟨a - Nat.find hex, Nat.sub_add_cancel (Nat.find_min' hex hga)⟩
  rw [← (add_left_injective (Nat.find hex)).tsum_eq hsupp, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs
  · rw [← pow_add]
    refine pow_le_pow_of_le_one zero_le hy ?_
    rw [mul_add]
    omega
  · exact zero_le

private theorem prod_fin_le_add (A B : ℕ → ℝ≥0∞)
    (h : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ≥0∞) * A j ≤ ((j + 2 : ℕ) : ℝ≥0∞) * B j) (n : ℕ) :
    ∏ j : Fin n, A j ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, B j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc (∏ j : Fin n, A j) * A n ≤ (((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, B j) * A n :=
          mul_le_mul_left ih _
      _ = (∏ j : Fin n, B j) * (((n + 1 : ℕ) : ℝ≥0∞) * A n) := by ring
      _ ≤ (∏ j : Fin n, B j) * (((n + 2 : ℕ) : ℝ≥0∞) * B n) := mul_le_mul_right (h n) _
      _ = ((n + 1 + 1 : ℕ) : ℝ≥0∞) * ((∏ j : Fin n, B j) * B n) := by push_cast; ring

private theorem cons_fin_add_one (p : ℕ) {n : ℕ} (a : ℕ) (β : Fin n → ℕ) :
    fn75 p (Fin.cons a β : Fin (n + 1) → ℕ) =
      p * a + ∑ j : Fin n, ((j : ℕ) + 2) * p ^ ((j : ℕ) + 2) * β j := by
  simp only [fn75, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring_nf

private theorem aux_cons_fin_add (p : ℕ) {n : ℕ} (a : ℕ) (β : Fin n → ℕ) :
    aux33 p (Fin.cons a β : Fin (n + 1) → ℕ) = p * a + ∑ j : Fin n, p ^ ((j : ℕ) + 2) * β j := by
  simp only [aux33, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring_nf

private theorem sum_pow_mul_eq (y : ℝ≥0∞) (p : ℕ) : ∑' a : ℕ, y ^ (p * a) = (1 - y ^ p)⁻¹ := by
  simp_rw [pow_mul]
  exact ENNReal.tsum_geometric _

private theorem sum_lt_mul_add_pow_mul_add {y : ℝ≥0∞} (hy : y < 1) {p : ℕ} (hp : 0 < p)
    {g K D S : ℕ} (hS : S = K + D) :
    ∑' a : ℕ, (if g < p * a + K then y ^ (p * a + S) else 0) ≤ y ^ g * (1 - y ^ p)⁻¹ * y ^ D := by
  calc ∑' a : ℕ, (if g < p * a + K then y ^ (p * a + S) else 0)
        = (∑' a : ℕ, if g < p * a + K then y ^ (p * a) else 0) * y ^ S := by
          rw [← ENNReal.tsum_mul_right]
          congr 1
          funext a
          split_ifs <;> simp [pow_add]
    _ ≤ (y ^ (g - K) * ∑' a : ℕ, y ^ (p * a)) * y ^ S :=
          mul_le_mul_left (sum_lt_mul_add hy.le hp g K) _
    _ = (1 - y ^ p)⁻¹ * y ^ (g - K + S) := by rw [sum_pow_mul_eq, pow_add]; ring
    _ ≤ (1 - y ^ p)⁻¹ * y ^ (g + D) :=
          mul_le_mul_right (pow_le_pow_of_le_one zero_le hy.le (by omega)) _
    _ = y ^ g * (1 - y ^ p)⁻¹ * y ^ D := by rw [pow_add]; ring

private theorem add_one_ge_zero {y : ℝ≥0∞} (hy : y < 1) {p : ℕ} (hp : 0 < p) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹ ≤
      ((j + 2 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹ := by
  have hc : 0 < (j + 1) * p ^ (j + 2) := by positivity
  have hle : (j + 1) * p ^ (j + 2) ≤ (j + 2) * p ^ (j + 2) := Nat.mul_le_mul_right _ (by omega)
  have h := NSAux32.ge_zero_mul_one hy hc hle
  have h6 : ((p ^ (j + 2) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine (ENNReal.mul_le_mul_iff_right h6 (ENNReal.natCast_ne_top _)).mp ?_
  calc ((p ^ (j + 2) : ℕ) : ℝ≥0∞) * (((j + 1 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹)
        = (((j + 1) * p ^ (j + 2) : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹ := by
          push_cast; ring
    _ ≤ (((j + 2) * p ^ (j + 2) : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹ := h
    _ = ((p ^ (j + 2) : ℕ) : ℝ≥0∞) *
          (((j + 2 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹) := by
          push_cast; ring

private theorem pow_of_sum_fin {p : ℕ} (hp : 0 < p) {y : ℝ≥0∞} (hy : y < 1) (n g : ℕ) :
    ∑' α : Fin (n + 1) → ℕ, (if g < aux33 p α then y ^ fn75 p α else 0) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * y ^ g * ∑' α : Fin (n + 1) → ℕ, y ^ fn75 p α := by
  have f3 : ∑' α : Fin (n + 1) → ℕ, y ^ fn75 p α =
      (1 - y ^ p)⁻¹ * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹ := by
    rw [sum_cons_of_sum_eq]
    simp_rw [cons_fin_add_one, pow_add, ENNReal.tsum_mul_right, sum_pow_mul_eq, ENNReal.tsum_mul_left]
    rw [pow_sum_mul_eq]
  rw [sum_cons_of_sum_eq]
  simp_rw [aux_cons_fin_add, cons_fin_add_one]
  calc ∑' β : Fin n → ℕ, ∑' a : ℕ, (if g < p * a + ∑ j : Fin n, p ^ ((j : ℕ) + 2) * β j
          then y ^ (p * a + ∑ j : Fin n, ((j : ℕ) + 2) * p ^ ((j : ℕ) + 2) * β j) else 0)
        ≤ ∑' β : Fin n → ℕ,
          y ^ g * (1 - y ^ p)⁻¹ * y ^ (∑ j : Fin n, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 2) * β j) :=
        ENNReal.tsum_le_tsum fun β => sum_lt_mul_add_pow_mul_add hy hp (by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring)
    _ = y ^ g * (1 - y ^ p)⁻¹ * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 2)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, pow_sum_mul_eq]
    _ ≤ y ^ g * (1 - y ^ p)⁻¹ *
          (((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹) :=
        mul_le_mul_right (prod_fin_le_add (fun j => (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹)
          (fun j => (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹) (add_one_ge_zero hy hp) n) _
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * y ^ g * ∑' α : Fin (n + 1) → ℕ, y ^ fn75 p α := by
        rw [f3]; ring

theorem leImp17 : LeImpZero8 := by
  intro p m g T hp hT hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact pow_of_sum_fin (by omega) (div_lt_one2 hp hT) n g

end Arithmetic2.DimCount
