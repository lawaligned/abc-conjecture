import Arithmetic.ExplicitBounds.SubspaceTheorem.OneAddLogAbsDiscr
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSFintypeImpZero
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem zero_lt_absNorm (v : FinitePlace K) : 0 < absNormAsIdealDef v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  unfold absNormAsIdealDef
  exact_mod_cast Nat.pos_of_ne_zero h0

theorem exp_sumInfinite_eqInf_eq {n R : ℕ} (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin R)
    (f4 : FinitePlace K → Fin n → Fin R) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) :
    Real.exp (sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T f3 f4) a b) =
      (∏ w, (∏ i, Real.exp (b w i)) ^ w.mult) * ∏ v ∈ T, ∏ i, absNormAsIdealDef v ^ (-(a v i : ℤ)) := by
  show Real.exp ((∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (absNormAsIdealDef v)) = _
  rw [Real.exp_sub, Real.exp_sum, Real.exp_sum, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul, Real.exp_sum]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (zero_lt_absNorm v), zpow_neg, zpow_natCast]

end ExplicitBounds2.SubspaceTheorem2.NSFintypeImpZero
