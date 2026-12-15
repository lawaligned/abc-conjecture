module

public import Arithmetic.CoreLib.Counting.ZModDefExistsFin
import Support.NSAux.Lemmas2

@[expose] public section

open Finset

namespace CoreLib.NSAbsSumMem.NSDef4

open NSAux31 Counting

variable {k D : ℕ}

private theorem sum_iff_add_zero (S : BoolCube k → Prop) [DecidablePred S] {c : BoolCube k → ℝ}
    (hc : ∀ u, (if S u then 1 else 0 : ℝ) = ∑ ξ, c ξ * subOnePow ℝ k ξ u) (g : BoolCube k) :
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) = 2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * subOnePow ℝ k ξ g) := by
  have hshift : ∑ u, (if S (u + g) then 1 else 0 : ℝ) = ∑ u, if S u then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight g) fun u => if S u then 1 else 0
  rw [← conv c g, ← sum_boole, two_mul (∑ u, _), mul_sum]
  nth_rewrite 2 [← hshift]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← hc, ← hc]
  by_cases h : S u <;> by_cases h' : S (u + g) <;> simp [h, h']
  norm_num

private theorem mul_abs_mul_pow (g : Fin D → BoolCube k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, subOnePow ℝ k ξ (g p) ≤ D) (S : BoolCube k → Prop)
    [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, c0, hc⟩ := of_exists4 fun u => if S u then 1 else 0
  rw [sum_boole] at c0
  have h6 : (#{u | S u} : ℝ) = 2 ^ k * ∑ ξ, c ξ ^ 2 := by
    have := sum_iff_add_zero S hc 0
    simp only [add_zero, ite_true, sum_const_zero, subOne_eq_subOne2 _ (0 : BoolCube k), subOne_zero_eq_one, mul_one] at this
    linarith
  have x2 : ∑ ξ, c ξ ^ 2 * (2 * ∑ p, subOnePow ℝ k ξ (g p)) ≤ (∑ ξ, c ξ ^ 2) * D + c 0 ^ 2 * D := by
    rw [sum_mul, ← sum_ite_eq_of_mem' univ 0 (fun ξ => c ξ ^ 2 * D) (mem_univ _), ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    by_cases q : ξ = 0
    · simp [q, subOne_zero_eq_one]
      linarith
    · simpa [q] using mul_le_mul_of_nonneg_left (hg ξ q) (sq_nonneg (c ξ))
  simp only [mul_left_comm _ (2 : ℝ), ← mul_sum _ _ (2 : ℝ)] at x2
  simp only [sum_iff_add_zero S hc, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have := mul_le_mul_of_nonneg_left x2 (mul_pos hN hN).le
  linear_combination this - D * 2 ^ k * h6 + D * (c 0 * 2 ^ k + #{u | S u}) * c0

private theorem mul_min_abs_not (g : Fin D → BoolCube k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, subOnePow ℝ k ξ (g p) ≤ D) (S : BoolCube k → Prop)
    [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : BoolCube k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := mul_abs_mul_pow g hg S
  have x2 : ∑ p, ∑ u, (if S u ↔ S (u + g p) then (0 : ℝ) else 1) =
      #{p : BoolCube k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    rw [← sum_boole, Fintype.sum_prod_type_right]
    simp only [ite_not]
  have h6 : #{u | S u} + #{u | ¬ S u} = 2 ^ k := by
    rw [card_filter_add_card_filter_not]
    simp
  rw [x2, show (2 : ℝ) ^ k - #{u | S u} = #{u | ¬ S u} from sub_eq_of_eq_add' (by exact_mod_cast h6.symm)] at h
  replace h : D * (#{u | S u} * #{u | ¬ S u}) ≤ 2 ^ k * #{p : BoolCube k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    exact_mod_cast h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
  have h8 : 2 ^ k * min #{u | S u} #{u | ¬ S u} ≤ 2 * (#{u | S u} * #{u | ¬ S u}) := by
    rw [← h6]
    rcases le_total #{u | S u} #{u | ¬ S u} with q | q
    · rw [min_eq_left q]
      nlinarith
    · rw [min_eq_right q]
      nlinarith
  nlinarith [Nat.mul_le_mul_left D h8]

theorem aux127 (hD : 0 < D) {g : Fin D → Fin k → zModDefExistsFin}
    (hg : ∀ (S : (Fin k → zModDefExistsFin) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → zModDefExistsFin) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → zModDefExistsFin) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → zModDefExistsFin) (hu : S u) : S v := by
  classical
  by_contra fn94
  have h := hg S
  simp only [← hS, not_true, filter_false, card_empty] at h
  have h1 : 0 < #{u | S u} := card_pos.2 ⟨u, by simpa⟩
  have h2 : 0 < #{u | ¬ S u} := card_pos.2 ⟨v, by simpa⟩
  exact absurd h (not_le.2 (Nat.mul_pos hD (lt_min h1 h2)))

theorem zMod_span_zMod_range_of_exists_fin (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → zModDefExistsFin, Submodule.span zModDefExistsFin (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → zModDefExistsFin) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → zModDefExistsFin) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := existsLe (k := a * a) a le_rfl
  have x2 := fun S [DecidablePred S] => mul_min_abs_not g (by exact_mod_cast hg) S
  refine ⟨g, eq_top_iff.2 fun v _ => ?_, x2⟩
  refine aux127 (by positivity) x2 (· ∈ Submodule.span zModDefExistsFin (Set.range g)) (fun u p => ?_) 0 v
    (zero_mem _)
  exact (Submodule.add_mem_iff_left _ (Submodule.subset_span (Set.mem_range_self p))).symm

end CoreLib.NSAbsSumMem.NSDef4
