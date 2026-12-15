module

public import Arithmetic.CoreLib.ProjLine.DimOfEqBoxProd
public import Arithmetic.CoreLib.RFiltration.InnerIndicStepEqInnerIndicStep
public import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul
public import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

private theorem integral_eq_integral_add {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := funext fun a => by
    rcases le_or_gt a R with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa using h), low a h, add_zero]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa using h), high a h, zero_add]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self ((Set.Ioi (R - 1)).indicator f) 1, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

private theorem tendsto_eq_gt_div_atTop {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N - N * m + q * m := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => ring
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).add_const m
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with q hq h0
  have : (q : ℝ) ≠ 0 := by positivity
  rw [lin q hq]
  field_simp

private theorem tendsto_atTop3 {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, lim, imp2⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h₁ := abs_le.1 (imp2 q)
  have h₂ := abs_le.1 (imp2 N)
  have h₃ := abs_lt.1 (hN q hq)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

section
variable {J : Type} [Fintype J]
theorem dist_theoremImp_pow_eq (x y : J → M.F) : dist (theoremImpStep x) (theoremImpStep y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, inner__theoremImp_eq_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem indic_boxProd_eq_theoremImp (S : J → M.Sub Unit) : RFiltration.indic (boxProd S) = theoremImpStep fun j => RFiltration.indic (S j) := by
  ext1
  funext a
  change _ = boxProd fun j => (RFiltration.indic (S j)).step a
  simp only [RFiltration.indic_step_eq_le]
  split_ifs
  exacts [boxProd_eq_gt_top.symm, rfl, boxProd_eq_gt_bot_sub_unit_eq.symm]
end

theorem finEq_step_eq_boxProd_fin_eq_gt (z : M.F) (q : ℕ) (a : ℝ) : (finEqGtAuxDef z q).step a = boxProd fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem dist_finEq_eq_sqrt (z z' : M.F) (q : ℕ) : dist (finEqGtAuxDef z q) (finEqGtAuxDef z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, finEqGtAuxDef, finEqGtAuxDef, dist_theoremImp_pow_eq]
  simp [RFiltration.dist_aux_eq_dist2]

theorem aux110 {z : M.F} {R : ℕ} (h : IntegralIn z R) : z.Eq5 R where
  low a ha := top_le_iff.1 (h.2.1 ▸ z.anti ha)
  high a ha := by
    rw [h.1 a, ← le_bot_iff, ← h.2.2]
    refine z.anti ?_
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this

namespace SatIsSaturatedNamespace
variable (𝔟 : SatIsSaturatedNamespace M) {g : Matrix (Fin 2) (Fin 2) K}

def inner_FinEqIndic (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  inner_ (finEqGtAuxDef z q) (RFiltration.indic (𝔟.fn125 g q)) - inner_ (finEqGtAuxDef (0 : M.F) q) (RFiltration.indic (𝔟.fn125 g q))

def eqGtStep (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.dimOfEqBoxProd g q fun i => z.step (a - i)

theorem integrable_eq_gt_eqGt_sub_eqGt (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.eqGtStep g q z a - 𝔟.eqGtStep g q z' a := by
  have := (RFiltration.integrable_eq_gt_step_sub_le_zero2 (𝔟.fn125 g q) (finEqGtAuxDef z q)).sub
    (RFiltration.integrable_eq_gt_step_sub_le_zero2 (𝔟.fn125 g q) (finEqGtAuxDef z' q))
  exact this.congr (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem innerFin_sub_innerFin_eq (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.inner_FinEqIndic g z q - 𝔟.inner_FinEqIndic g z' q = ∫ a, (𝔟.eqGtStep g q z a - 𝔟.eqGtStep g q z' a) := by
  rw [inner_FinEqIndic, inner_FinEqIndic, sub_sub_sub_cancel_right, inner__eq_inner_, inner__eq_inner_ (finEqGtAuxDef z' q), RFiltration.inner__indic_eq_integral_step_sub_le,
    RFiltration.inner__indic_eq_integral_step_sub_le, ← integral_sub (RFiltration.integrable_eq_gt_step_sub_le_zero2 _ _) (RFiltration.integrable_eq_gt_step_sub_le_zero2 _ _)]
  exact integral_congr_ae (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem innerFin_zero_eq_zero (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.inner_FinEqIndic g 0 q = 0 := sub_self _

theorem innerFin_eq_sub (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.inner_FinEqIndic g z q = ∫ a, (𝔟.eqGtStep g q z a - 𝔟.eqGtStep g q 0 a) := by
  rw [← innerFin_sub_innerFin_eq, innerFin_zero_eq_zero, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem eqGt_add_eq_eqGt {z : M.F} {R : ℝ} (hz : z.Eq5 R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.eqGtStep g (q + n) z a = 𝔟.eqGtStep g q z a + n * 𝔟.fn262 :=
  𝔟.dimOf_add_eq_dimOf_add_mul hg (fun i hi => hz.low _ (by linarith [(Nat.cast_le (α := ℝ)).2 hi])) n

theorem eqGt_add_one_eq {z : M.F} {R : ℝ} (hz : z.Eq5 R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.eqGtStep g (q + 1) z a = 𝔟.eqGtStep g q z (a - 1) := by
  rw [eqGtStep, 𝔟.dimOf_add_one_eq_dimOf_eq_gt hg (hz.high _ (by simpa using h)), eqGtStep]
  simp only [Nat.cast_succ, sub_sub, add_comm]

theorem eqGt_mul_zero_eq {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.eqGtStep g (2 * R) 0 a = R * 𝔟.fn262 := by
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    have : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
    exact RFiltration.const_rFiltration_step_eq (by linarith [h.1])
  have top := 𝔟.dimOf_add_eq_dimOf_add_mul hg (q := 0) (X := fun i => (0 : M.F).step (a - (i + R : ℕ)))
    (fun i _ => RFiltration.const_rFiltration_step_eq_top (by push_cast; linarith [h.2, i.cast_nonneg (α := ℝ)])) R
  rw [dimOf_zero_eq_zero, zero_add, zero_add] at top
  rw [two_mul, eqGtStep, 𝔟.dimOf_add_eq_dimOf hg R bot, top]

theorem innerFin_add_one_eq {z : M.F} {R : ℕ} (hz : z.Eq5 R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.inner_FinEqIndic g z (q + 1) =
    𝔟.inner_FinEqIndic g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.eqGtStep g (2 * R) z a - R * 𝔟.fn262) := by
  have h0 : (0 : M.F).Eq5 R := RFiltration.zero_rFiltration_zero.mono R.cast_nonneg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [innerFin_eq_sub, innerFin_eq_sub, integral_eq_integral_add (𝔟.integrable_eq_gt_eqGt_sub_eqGt g (2 * R + n) z 0) R]
  · congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ha
    have le : a ≤ (2 * R : ℕ) - R := by push_cast; linarith [ha.2]
    rw [𝔟.eqGt_add_eq_eqGt hg hz le, 𝔟.eqGt_add_eq_eqGt hg h0 le, 𝔟.eqGt_mul_zero_eq hg ha]
    ring
  · intro a ha
    have le : a ≤ (2 * R + n : ℕ) - R := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [𝔟.eqGt_add_eq_eqGt hg hz le, 𝔟.eqGt_add_eq_eqGt hg h0 le]
    ring
  · intro a ha
    rw [𝔟.eqGt_add_one_eq hg hz _ ha, 𝔟.eqGt_add_one_eq hg h0 _ ha]

theorem aux182 (z z' : M.F) (q : ℕ) :
    |𝔟.inner_FinEqIndic g z q / q - 𝔟.inner_FinEqIndic g z' q / q| ≤ √𝔟.fn262 * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Nat.cast_zero, div_zero, sub_zero, abs_zero]
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := abs_inner__sub_inner_ (RFiltration.indic (𝔟.fn125 g q)) (finEqGtAuxDef z q) (finEqGtAuxDef z' q)
  rw [← Real.sqrt_sq (zero_le_nrm _), RFiltration.nrm_indic_pow_eq, FinSystem.eq_dimOf, 𝔟.dimOf_eq_mul hg, dist_finEq_eq_sqrt,
    Real.sqrt_mul hq'.le, mul_mul_mul_comm, Real.mul_self_sqrt hq'.le] at h
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀' hq', inner_FinEqIndic, inner_FinEqIndic, sub_sub_sub_cancel_right, inner__eq_inner_,
    inner__eq_inner_ (finEqGtAuxDef z' q)]
  exact h

theorem tendsto_eq_gt_innerFin_div_atTop_integral {z : M.F} {R : ℕ} (hz : z.Eq5 R) : Tendsto (fun q : ℕ => 𝔟.inner_FinEqIndic g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.eqGtStep g (2 * R) z a - R * 𝔟.fn262))) :=
  tendsto_eq_gt_div_atTop fun _ hq => 𝔟.innerFin_add_one_eq hg hz hq

theorem tendsto_eq_gt_innerFin (z : M.F) : Tendsto (fun q : ℕ => 𝔟.inner_FinEqIndic g z q / q) atTop (𝓝 (𝔟.eqEq3 g z)) := by
  refine tendsto_nhds_limUnder (tendsto_atTop3 fun ε hε => ?_)
  have lim := (RFiltration.tendsto_eq_gt_dist_aux_atTop_zero z).const_mul √𝔟.fn262
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  exact ⟨_, _, 𝔟.tendsto_eq_gt_innerFin_div_atTop_integral hg (R := n) (RFiltration.aux323 z n),
    fun q => (𝔟.aux182 hg _ _ q).trans hn.le⟩

theorem eqEq_eq_integral_sub {z : M.F} {R : ℕ} (hz : z.Eq5 R) :
    𝔟.eqEq3 g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.eqGtStep g (2 * R) z a - R * 𝔟.fn262) :=
  tendsto_nhds_unique (𝔟.tendsto_eq_gt_innerFin hg z) (𝔟.tendsto_eq_gt_innerFin_div_atTop_integral hg hz)

theorem abs_eqEq_sub_eqEq (z z' : M.F) : |𝔟.eqEq3 g z - 𝔟.eqEq3 g z'| ≤ √𝔟.fn262 * dist z z' :=
  le_of_tendsto' ((𝔟.tendsto_eq_gt_innerFin hg z).sub (𝔟.tendsto_eq_gt_innerFin hg z')).abs (𝔟.aux182 hg z z')

end SatIsSaturatedNamespace
end ProjLine
end CoreLib
