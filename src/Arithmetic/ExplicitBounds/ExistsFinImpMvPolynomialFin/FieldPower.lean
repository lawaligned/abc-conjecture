import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.FieldCharImpFieldPowerImpFieldPower

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open Polynomial

namespace FieldPowerSeriesMonic

variable {L : Type} [Field L]

theorem mul_pow_order_eq {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0)
    (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2
        ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end FieldPowerSeriesMonic

open FieldPowerSeriesMonic in
theorem fieldPower2 : FieldPowerSeriesMonic := by
  intro L _ P y hP hunit h6 hy
  by_contra h0
  set m := y.order.toNat
  have h8 : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [h8, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have h9 : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := mul_pow_order_eq (h9 k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) h8 k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk x2
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm x2)
      apply PowerSeries.coeff_of_lt_order
      rw [mul_pow_order_eq (h9 k hk) h8 k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [h6, map_zero] at key
  exact key rfl

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
