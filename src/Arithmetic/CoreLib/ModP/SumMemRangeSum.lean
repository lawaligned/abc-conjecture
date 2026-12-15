module

public import Arithmetic.CoreLib.ModP.MapPtEmbDef

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
namespace NSDef2
open MetricCone Convexity ProjLine LatticeSystem.Sub FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem sum_mem_range_sum_mem_range_add (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem sum_mem_range_eq_mul_sub_one (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem step_eq_top2 {x : M.F} {R : ℕ} (h : IntegralIn x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (h.2.1 ▸ x.anti ha)

theorem sum_sub_dimOf {x : M.F} {c : ℕ} (h : IntegralIn x c) :
    ∑ j ∈ Finset.range (2 * c), (M.totalOf - dimOf (x.step (c - j))) = mulTotalOfSub x c := by
  rw [Finset.sum_sub_distrib, ← h.average_eq2, mulTotalOfSub]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem sum_mem_range_mul_totalOf_sub_dimOf {x : M.F} {c : ℕ} (h : IntegralIn x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.totalOf - dimOf (x.step (c - j))) = nrmPowSub x c := by
  have e : ∑ j ∈ Finset.range (2 * c), (2 * (c - j : ℝ) - 1) * dimOf (x.step (c - j)) =
      (2 * c - 1) * (x.average + c * M.totalOf) - 2 * ∑ j ∈ Finset.range (2 * c), (j : ℝ) * dimOf (x.step (c - j)) := by
    rw [h.average_eq2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [nrmPowSub, h.nrm_pow_eq, e, sum_mem_range_eq_mul_sub_one]
  push_cast
  ring

theorem sum_mem_range_sum3 {x : M.F} {c : ℕ} (h : IntegralIn x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.totalOf - dimOf (x.step (c - j))) =
      q * mulTotalOfSub x c - nrmPowSub x c := by
  rw [sum_mem_range_sum_mem_range_add, ← sum_sub_dimOf h, ← sum_mem_range_mul_totalOf_sub_dimOf h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm).trans
    (Finset.sum_subset (Finset.range_mono hq) fun j _ hj => ?_)
  have : (2 * c : ℝ) ≤ j := by exact_mod_cast not_lt.1 (mt Finset.mem_range.2 hj)
  rw [step_eq_top2 h (by linarith), FinSystem.totalOf, sub_self, mul_zero]

end NSDef2
end CoreLib.ModP
