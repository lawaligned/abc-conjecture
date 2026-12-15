module

public import Arithmetic.CoreLib.ModP.StructAndNN

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLineZeroEq
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)} {η l : ℝ}

theorem windowInd_eq_one {μ : ℝ} (hμ : μ ∈ window η l) : windowInd η l μ = 1 := Set.indicator_of_mem hμ _
theorem windowInd_eq_zero {μ : ℝ} (hμ : μ ∉ window η l) : windowInd η l μ = 0 := Set.indicator_of_notMem hμ _
omit [Fact p.Prime] in
theorem zero_lt12 (h : Struct39 p η l) : 0 < lo η l := mul_pos (by linarith [h.field51]) (by linarith [h.ltOneDiv])
omit [Fact p.Prime] in
theorem upperEnd_eq_mul_exp (h : Struct39 p η l) : upperEnd η l = lo η l * Real.exp (logRatio η) := by
  have : 0 < 1 - η / 4 := by linarith [h.ltOneDiv]
  rw [logRatio, Real.exp_log (div_pos (by linarith [h.zeroLt6]) this), upperEnd, lo, mul_assoc, mul_div_cancel₀ _ this.ne']

section Dist
variable (B : FinSystemZeroFbarMassTotalOf p M) (hm : B.m = restrictIcoOne p) (h : Struct39 p η l) {d : Vec p} (hd : d ≠ 0) {a a' : ℝ → ℝ≥0}
  (ha : AdmissibleWt p a) (ha' : AdmissibleWt p a')
private theorem mem_ico_one : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.ico_one_eq_zero2
private theorem integrable_eq_gt_pow4 (n : ℕ) : Integrable (fun μ => μ ^ n * (windowInd η l μ : ℝ)) B.m := by
  refine Integrable.of_bound (C := p ^ n) (Measurable.aestronglyMeasurable
    ((measurable_id.pow_const n).mul (measurable_coe_nnreal_real.comp (admissibleWt_windowInd (p := p) η l).1))) ?_
  filter_upwards [mem_ico_one B] with μ hμ
  have h0 : 0 ≤ μ := zero_le_one.trans hμ.1
  by_cases hw : μ ∈ window η l
  · simpa [windowInd_eq_one hw, abs_of_nonneg h0] using pow_le_pow_left₀ h0 hμ.2.le n
  · simp [windowInd_eq_zero hw]
include hm h hd ha ha'
theorem dist_pow_eq_pow (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * windowInd η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * logRatio η + 2 * A * b * (upperEnd η l - lo η l) + b ^ 2 * ((upperEnd η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨i₀, i₁, i₂⟩ := h.integral_windowInd_eq_logRatio_integral
  have n₀ : Integrable (fun μ => (windowInd η l μ : ℝ)) B.m := by simpa using integrable_eq_gt_pow4 (η := η) (l := l) B 0
  have n₁ : Integrable (fun μ => μ * (windowInd η l μ : ℝ)) B.m := by simpa using integrable_eq_gt_pow4 (η := η) (l := l) B 1
  rw [dist_eq3 B ha ha' hd, ← i₀, ← i₁, ← i₂, ← hm, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (n₀.const_mul _) (n₁.const_mul _)]
  refine Eq.trans (integral_congr_ae ?_)
    (integral_add ((n₀.const_mul _).add (n₁.const_mul _)) ((integrable_eq_gt_pow4 B 2).const_mul _))
  filter_upwards [mem_ico_one B] with μ hμ
  rw [e μ hμ]
  by_cases hw : μ ∈ window η l
  · rw [windowInd_eq_one hw, NNReal.coe_one]
    ring
  · simp [windowInd_eq_zero hw]
omit ha' in
theorem nrm_pow_eq_pow_mul_logRatio_add (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * windowInd η l μ) :
    nrm (B.F a d) ^ 2 = A ^ 2 * logRatio η + 2 * A * b * (upperEnd η l - lo η l) + b ^ 2 * ((upperEnd η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [nrm, ← zero_eq_zero B hd]
  exact dist_pow_eq_pow B hm h hd ha admissibleWt_zero A b fun μ hμ => by simpa using e μ hμ
theorem dist_le_sqrt {c : ℝ} (hc : 0 ≤ c) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * windowInd η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(logRatio η) := by
  have n₀ : Integrable (fun μ => (windowInd η l μ : ℝ)) B.m := by simpa using integrable_eq_gt_pow4 (η := η) (l := l) B 0
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_eq3 B ha ha' hd, ← h.integral_windowInd_eq_logRatio_integral.1, ← hm, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (n₀.const_mul _) ?_
  filter_upwards [mem_ico_one B] with μ hμ
  refine (sq_le_sq.2 ((e μ hμ).trans (le_abs_self _))).trans_eq ?_
  by_cases hw : μ ∈ window η l
  · simp [windowInd_eq_one hw]
  · simp [windowInd_eq_zero hw]
end Dist

def mulSubToNNReal (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def absNeZero (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem admissibleWt_mulSub (hγ : AdmissibleWt p γ) (k : ℕ) : AdmissibleWt p (mulSubToNNReal k γ) := (hγ.smul k).aux36 measurable_real_toNNReal
theorem admissibleWt_absNe (hγ : AdmissibleWt p γ) : AdmissibleWt p (absNeZero γ) :=
  AdmissibleWt.fn177.indicator2 (hγ.1 (measurableSet_singleton 0).compl)
theorem mulSub_eq_zero_and (h : γ μ = 0) : mulSubToNNReal k γ μ = 0 ∧ absNeZero γ μ = 0 := by simp [mulSubToNNReal, absNeZero, h]
theorem mulSub_eq_mul_sub (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (mulSubToNNReal k γ μ : ℝ) = k * γ μ - μ ∧ (absNeZero γ μ : ℝ) = μ := by
  have ne : γ μ ≠ 0 := fun e => by rw [e] at h; simp at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
  rw [mulSubToNNReal, NNReal.coe_sub le, absNeZero, Set.indicator_of_mem (show μ ∈ {μ | γ μ ≠ 0} from ne),
    Real.coe_toNNReal _ h0.le]
  exact ⟨by push_cast; rfl, rfl⟩

end CoreLib.ModP.NSLineZeroEq
