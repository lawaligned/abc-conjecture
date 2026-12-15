import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.SubLogMul
import Arithmetic.CoreLib.NSAuxTruncLe.SumMemRangeMulEqAdd
import Arithmetic.CoreLib.NSAbsLeBinary.AuxBinaryMonomialsAddOne
import Arithmetic.CoreLib.NSFinMulTheorem.SubSumFieldTheorem

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSGlobalSystemDegree
open CoreLib CoreLib.GlobalSystem MetricCone

variable {A : GlobalSystem} (d : DegreeFn A) {k : ℕ}

private theorem sum_mem_range_mul (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range, Finset.mem_Ioc] at he ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro e _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro e _
    push_cast
    rfl

private theorem sum_mem_relIncl_zero (E : Data2FinImpMatrixFin A k) (h₀ : E.Pred49 (0, 1)) (s : Finset Nat.Primes)
    (e : ℕ) :
    ∑ ℓ ∈ s, A.relInclOfMapCastMatInclOf ℓ (NSAuxTruncLe.ev 0 (e + 1)) (E.fn138 (e + 1)) * Real.log ℓ ≤
      d.deg (E.fn138 e) - d.deg (E.fn138 (e + 1)) + d.deg ((E.eq20 (0, 1)).step ((E.eq_add : ℝ) - e)) +
        4 * mulLogMul (2 * e + 2) := by
  have word := struct40 E.toData2 E.fin
  have part : ∑ ℓ ∈ s, A.relInclOfMapCastMatInclOf ℓ (NSAuxTruncLe.ev 0 (e + 1)) (E.fn138 (e + 1)) * Real.log ℓ ≤
      A.fn119 (NSAuxTruncLe.ev 0 (e + 1)) (E.fn138 (e + 1)) := by
    simp only [mul_comm _ (Real.log _)]
    exact (summable_primes_eq_gt_log_mul_relIncl (d.summable _ _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : oneNamespaceGlobalSystem (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [oneNamespaceGlobalSystem]
  have im : aux23 (NSAuxTruncLe.ev 0 (e + 1)) (E.fn138 (e + 1)) =
      (E.eq20 (0, 1)).step ((E.eq_add : ℝ) - e) := by
    simpa [hq] using NSAbsLeBinary.aux_binaryMonomials_add_one (p := (0, 1)) E (by rw [hq]; exact h₀) e
  have ev := NSAuxTruncLe.zero_le_mul_mulLog d (word (e + 1))
  have mul := NSAuxTruncLe.deg_aux_eqAdd_le d (word e)
  have h₁ : mulLogMul (e + 1 + 1) ≤ mulLogMul (2 * e + 2) := monotone_mulLog (by omega)
  have h₂ : mulLogMul (2 * e + 1) ≤ mulLogMul (2 * e + 2) := monotone_mulLog (by omega)
  rw [DegreeFn.fn269, NSAuxTruncLe.botEq_zero_add_one E h₀, im] at ev
  linarith

theorem sum_mem_sumMem_mul_log_le_sumSub (E : Data2FinImpMatrixFin A k) (h₀ : E.Pred49 (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, NSAuxTruncLe.sumMemRangeMulEqAdd E ℓ * Real.log ℓ ≤ sumSubZero d E := by
  have word := struct40 E.toData2 E.fin
  have hq : oneNamespaceGlobalSystem (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [oneNamespaceGlobalSystem]
  have fn225 : ProjLine.IntegralIn (E.eq20 (0, 1)) E.eq_add := by
    simpa [hq] using NSAbsLeBinary.integralIn13 (p := (0, 1)) E (by rw [hq]; exact h₀)
  have hD := d.subSum_eq_sub_sum (Struct24.triv A) (rangeStep2 E.toData2 E.fin (0, 1)) fn225
  simp only [d.subSum_triv_eq, d.degAdd_triv_eq_deg] at hD
  have lhs : ∑ ℓ ∈ s, NSAuxTruncLe.sumMemRangeMulEqAdd E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.eq_add),
      ∑ ℓ ∈ s, A.relInclOfMapCastMatInclOf ℓ (NSAuxTruncLe.ev 0 (e + 1)) (E.fn138 (e + 1)) * Real.log ℓ := by
    simp only [NSAuxTruncLe.sumMemRangeMulEqAdd, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.zero_le2 (E.fin v)
  rw [sumSubZero, lhs]
  rcases Nat.eq_zero_or_pos E.eq_add with hR | hR
  · have h6 : d.D (E.eq20 (0, 1)) = 0 := by simp [hD, hR]
    simp only [h6, hR, mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  have one : ∀ e ∈ Finset.range (2 * E.eq_add),
      ∑ ℓ ∈ s, A.relInclOfMapCastMatInclOf ℓ (NSAuxTruncLe.ev 0 (e + 1)) (E.fn138 (e + 1)) * Real.log ℓ ≤
        (d.deg (E.fn138 e) - d.deg (E.fn138 (e + 1))) +
          d.deg ((E.eq20 (0, 1)).step ((E.eq_add : ℝ) - e)) + 4 * mulLogMul (4 * E.eq_add) := fun e he => by
    have step := sum_mem_relIncl_zero d E h₀ s e
    have fn166 : mulLogMul (2 * e + 2) ≤ mulLogMul (4 * E.eq_add) := monotone_mulLog (by have := Finset.mem_range.1 he; omega)
    linarith
  have steps : ∑ e ∈ Finset.range (2 * E.eq_add), d.deg ((E.eq20 (0, 1)).step ((E.eq_add : ℝ) - e)) =
      -d.D (E.eq20 (0, 1)) := by
    rw [sum_mem_range_mul, hD, neg_neg]
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub', steps,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  push_cast at sum
  have fn231 := NSFinMulTheorem.sum_sub_add_sum E d hR (e := 2 * E.eq_add) (by omega) ∅
  simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at fn231
  have top := d.nonpos _ (word 0)
  have mul_mul_add := NSAuxTruncLe.mul_one_le_mul hR (NSAuxTruncLe.one_le13 E hR)
  linarith

end ExplicitBounds2.NSGlobalSystemDegree
