import Arithmetic.ExplicitBounds.SubspaceTheorem.LeImpFieldNumberFieldFinrank

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

theorem absNorm_asIdeal_ne_zero (v : FinitePlace F) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
  exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot

theorem log_prodMem_eq_sum_mem_log_absNorm (T : Finset (FinitePlace F)) :
    Real.log (prodMemAbsNorm T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
  unfold prodMemAbsNorm
  exact Real.log_prod fun v _ => absNorm_asIdeal_ne_zero v

theorem zero_le_log_prodMem (T : Finset (FinitePlace F)) : 0 ≤ Real.log (prodMemAbsNorm T) := by
  rw [log_prodMem_eq_sum_mem_log_absNorm]
  exact Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _

theorem sum_mem_sum_fin_mul_log_absNorm {N : ℕ} (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) -
        Real.log (prodMemAbsNorm T) ≤ sumMemSum T a := by
  rw [log_prodMem_eq_sum_mem_log_absNorm, ← Finset.sum_sub_distrib]
  unfold sumMemSum
  refine Finset.sum_le_sum fun v _ => ?_
  have hl := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hs : (∑ i, (a v i : ℝ)) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have h : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast h
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right hs hl
  linarith

theorem impLe6 : ImpLeImpImpLeImp := by
  intro x2 x3 N q d t u hN F _ _ hd B hB T x4 x5 y hy c a J hc hw fn94 hvol tendstoAtTop ξ hξ x6
  simp only [mulAddAddMulMul, mulAddOne11] at tendstoAtTop
  push_cast at tendstoAtTop
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have hT := zero_le_log_prodMem T
  have hB1 : 0 ≤ Real.log (maxOneISup B) := Real.log_nonneg (le_max_left _ _)
  have h6 : 0 ≤ oneAddLog3 T B := by unfold oneAddLog3; linarith
  have oneAddListHeight2_2 : oneAddLog B ≤ oneAddLog3 T B := by unfold oneAddLog oneAddLog3; linarith
  have h8 : Real.log (prodMemAbsNorm T) ≤ oneAddLog3 T B := by unfold oneAddLog3; linarith
  have h9 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) ≤ (x2 N q d (2 * t + 1) u : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 := mul_nonneg hA h6
  have h2 := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
  have h3 := mul_le_mul_of_nonneg_left oneAddListHeight2_2 hA
  have h5 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) (mulMulAddMul N q (2 * t + 1)))
  have x7 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (mulMulAddMul N q (2 * t + 1))) h6
  have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1)) h6
  have h10 : 0 ≤ J := by linarith
  have h11 : J ≤ (d : ℝ) * J := le_mul_of_one_le_left h10 h9
  have h14 : Real.log (prodMemAbsNorm T) ≤ (d : ℝ) * J / (2 * ((t : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine x3 N q d (2 * t + 1) u hN F hd B hB T x4 x5 y hy c a J hc hw fn94 ?_ (by linarith)
      (by linarith) ξ hξ x6
  · have hden : ((2 * t + 1 : ℕ) : ℝ) + 1 = 2 * ((t : ℝ) + 1) := by push_cast; ring
    rw [hden]
    have hX : (d : ℝ) * J / ((t : ℝ) + 1) = 2 * ((d : ℝ) * J / (2 * ((t : ℝ) + 1))) := by
      rw [show (2 : ℝ) * ((t : ℝ) + 1) = ((t : ℝ) + 1) * 2 by ring, ← div_div]
      ring
    rw [hX] at hvol
    have hex := sum_mem_sum_fin_mul_log_absNorm T a
    linarith

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
