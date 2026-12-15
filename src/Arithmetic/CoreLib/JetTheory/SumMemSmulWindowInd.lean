module
public import Arithmetic.CoreLib.ModP.ParMemStruct
public import Arithmetic.CoreLib.NSAbsFinEq.DivLeAndUpperEnd
import Arithmetic.CoreLib.ModP.EqRestrictIco2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.ImpIdemMul
open ModP hiding div2
open NSAbsFinEq.NSEq21

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance isFiniteMeasureRestrictIcoInst : IsFiniteMeasure (restrictIcoOne p) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  refine setLIntegral_mono' measurableSet_Ico fun μ hμ => ?_
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
theorem restrictIco_ico_one_eq_zero : restrictIcoOne p (Set.Ico 1 (p : ℝ))ᶜ = 0 := NSExistsVarPath.restrictIco_ico_one_eq_zero
theorem not_mem3 {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂restrictIcoOne p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (hs.ae_notMem _)

theorem lt_upperEnd (hη : 0 < η) (hl : 0 < l) : lo η l < upperEnd η l := by
  rw [lo, upperEnd]
  nlinarith
theorem le_and_upperEnd_le (hη : 0 < η) (hl : 0 < l) (h : window η l ⊆ Set.Ioo 2 (p / 2 : ℝ)) :
    2 ≤ lo η l ∧ upperEnd η l ≤ p / 2 := (Set.Ioo_subset_Ioo_iff (lt_upperEnd hη hl)).1 h
theorem struct17 (hp : 7 ≤ p) (hη : 0 < η) (h6 : η < 1 / 4) (hl : 0 < l) (h : 2 ≤ lo η l ∧ upperEnd η l ≤ p / 2) :
    Struct39 p η l := by
  rw [lo, upperEnd] at h
  exact ⟨hp, hη, h6, by nlinarith [h.1], by nlinarith [h.2]⟩

theorem sum_mem_smul_windowInd_eq {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperEnd η l ≤ lo η l') (c : ℝ → ℝ≥0)
    (hl : l ∈ Λ) (hμ : μ ∈ window η l) : (∑ l ∈ Λ, c l • windowInd η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
    simp [windowInd, Set.indicator_of_notMem fun hμ' => e (NSGeneralPosition2.eq87 hd hl' hl hμ' hμ)]]
  simp [windowInd, hμ]
theorem sum_mem_smul_windowInd {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ window η l) :
    (∑ l ∈ Λ, c l • windowInd η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [windowInd, hμ l hl]

def fn78 (p : ℕ) (η : ℝ) : ℕ := ⌈p / (div2 η - 1)⌉₊
open Classical in
def eq5 (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (fn78 p η)).image (mul9 1 η 2)).filter fun l => window η l ⊆ U
def aux29 (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 := ∑ l ∈ eq5 p U η, g (lo η l) • windowInd η l

theorem window_subset (hl : l ∈ eq5 p U η) : window η l ⊆ U := by
  classical exact (Finset.mem_filter.1 hl).2
theorem aux285 (hl : l ∈ eq5 p U η) : ∃ k, mul9 1 η 2 k = l := by
  classical
  obtain ⟨k, -, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, e⟩
theorem aux_eq_zero2 (hμ : μ ∉ U) : aux29 p U η g μ = 0 :=
  sum_mem_smul_windowInd _ fun _ hl h => hμ (window_subset hl h)

section StepEqStep
variable (hη : 0 < η) (h6 : η < 1 / 4)
include hη h6

theorem zero_lt19 (hl : l ∈ eq5 p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := aux285 hl
  have := one_pos.trans (one_lt_div_and hη h6).1
  exact div_pos (by positivity) (by linarith)
theorem upperEnd_le_of_mem_lt : ∀ l ∈ eq5 p U η, ∀ l' ∈ eq5 p U η, l < l' → upperEnd η l ≤ lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, rfl⟩ := aux285 hl
  obtain ⟨k', rfl⟩ := aux285 hl'
  rw [upperEnd_mul_eq_mul, mul_eq_mul_div_pow h6]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_lt_div_and hη h6).1.le
    ((strictMono_mul (by norm_num) hη h6 two_pos).lt_iff_lt.1 h)) (by norm_num)
theorem parMem (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) : NSGeneralPosition2.ParMemStruct p η (eq5 p U η) :=
  ⟨fun _ hl => struct17 hp hη h6 (zero_lt19 hη h6 hl)
    (le_and_upperEnd_le hη (zero_lt19 hη h6 hl) ((window_subset hl).trans hU)), upperEnd_le_of_mem_lt hη h6⟩

theorem le_div_pow : (p : ℝ) ≤ div2 η ^ fn78 p η := by
  have r := (one_lt_div_and hη h6).1
  have many : p / (div2 η - 1) ≤ fn78 p η := Nat.le_ceil _
  rw [div_le_iff₀ (by linarith)] at many
  linarith [one_add_mul_sub_le_pow (a := div2 η) (by linarith) (fn78 p η)]

theorem dist_le_mul_and (hμ : μ ∈ Set.Ioo 2 (p / 2 : ℝ)) (off : ∀ k : ℕ, μ ≠ 2 * div2 η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ aux29 p U η g μ = g x := by
  classical
  obtain ⟨r₁, r₂, -⟩ := one_lt_div_and hη h6
  obtain ⟨k, low, high⟩ := exists_nat_pow_near (x := μ / 2) (by linarith [hμ.1]) r₁
  have pos : 0 < div2 η ^ k := by positivity
  have h8 : lo η (mul9 1 η 2 k) = 2 * div2 η ^ k := by rw [mul_eq_mul_div_pow h6, one_mul]
  have h9 : upperEnd η (mul9 1 η 2 k) = 2 * div2 η ^ (k + 1) := by rw [upperEnd_mul_eq_mul, one_mul]
  have mem : μ ∈ window η (mul9 1 η 2 k) := by
    rw [window, h8, h9]
    exact ⟨lt_of_le_of_ne (by linarith) (off k).symm, by linarith⟩
  have short : 2 * div2 η ^ (k + 1) - 2 * div2 η ^ k ≤ η * μ := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le, mul_le_mul_of_nonneg_left low hη.le]
  have lt : k < fn78 p η := by
    refine (pow_lt_pow_iff_right₀ r₁).1 (lt_of_lt_of_le ?_ (le_div_pow hη h6))
    linarith [hμ.1, hμ.2]
  have sub : window η (mul9 1 η 2 k) ⊆ U := fun x hx => ball (by
    rw [window, h8, h9] at hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2])
  refine ⟨_, ?_, sum_mem_smul_windowInd_eq (upperEnd_le_of_mem_lt hη h6) _
    (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 lt), sub⟩) mem⟩
  rw [h8, Real.dist_eq, abs_le]
  constructor <;> nlinarith [hμ.1]

theorem aux504 (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C) (μ : ℝ) :
    aux29 p U η g μ ≤ C := by
  by_cases hμ : ∃ l ∈ eq5 p U η, μ ∈ window η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    obtain ⟨low, high⟩ := le_and_upperEnd_le hη (zero_lt19 hη h6 hl) ((window_subset hl).trans hU)
    refine (sum_mem_smul_windowInd_eq (upperEnd_le_of_mem_lt hη h6) _ hl hμ).trans_le (hC _ ⟨by linarith, ?_⟩)
    linarith [hμ.1, hμ.2]
  · exact (sum_mem_smul_windowInd _ fun l hl h => hμ ⟨l, hl, h⟩).trans_le zero_le
end StepEqStep

def fn130 (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem zero_lt18 (n : ℕ) : 0 < fn130 n := by unfold fn130; positivity
theorem lt_one_div (n : ℕ) : fn130 n < 1 / 4 := by
  have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  rw [fn130]
  linarith
theorem tendsto_atTop_zero2 : Tendsto fn130 atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 5
  rwa [zero_div] at this

theorem tendsto_eq_gt3 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ 2 * div2 (fn130 n) ^ k) :
    Tendsto (fun n => aux29 p U (fn130 n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (hU.mem_nhds hμ) (hg.continuousAt.preimage_mem_nhds hV))
    have small : Tendsto (fun n => fn130 n * μ) atTop (𝓝 0) := by simpa using tendsto_atTop_zero2.mul_const μ
    filter_upwards [small.eventually_le_const hr] with n hn
    obtain ⟨x, hx, e⟩ := dist_le_mul_and (g := g) (zero_lt18 n) (lt_one_div n) (hU' hμ) (off n)
      ((Metric.closedBall_subset_closedBall hn).trans (sub.trans Set.inter_subset_left))
    rw [Set.mem_preimage, e]
    exact (sub (hx.trans hn)).2
  · simp only [aux_eq_zero2 hμ, Set.indicator_of_notMem hμ, tendsto_const_nhds]

variable [Fact p.Prime]
theorem admissibleWt_aux : AdmissibleWt p (aux29 p U η g) := NSGeneralPosition2.admissibleWt_sum_mem fun l _ => (admissibleWt_windowInd η l).smul _

theorem tendsto_eq_gt_integral_zero (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : AdmissibleWt p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - aux29 p U (fn130 n) g μ : ℝ) ^ 2 ∂restrictIcoOne p) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have lim := tendsto_integral_of_dominated_convergence (μ := restrictIcoOne p) (f := fun _ => (0 : ℝ))
    (F := fun n μ => ((U.indicator g μ : ℝ≥0) - aux29 p U (fn130 n) g μ : ℝ) ^ 2) (fun _ => (C : ℝ) ^ 2)
    (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · simpa using lim
  · exact (((hg'.1.indicator hU.measurableSet).coe_nnreal_real.sub
      admissibleWt_aux.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · filter_upwards [mem_ae_iff.2 (restrictIco_ico_one_eq_zero (p := p))] with μ hμ
    have h₁ : ((U.indicator g μ : ℝ≥0) : ℝ) ≤ C := (Set.indicator_le_self U g μ).trans (hC' μ hμ)
    have h₂ : (aux29 p U (fn130 n) g μ : ℝ) ≤ C := aux504 (zero_lt18 n) (lt_one_div n) hU' hC' μ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> linarith [(U.indicator g μ).coe_nonneg, (aux29 p U (fn130 n) g μ).coe_nonneg]
  · filter_upwards [not_mem3 (p := p)
      (Set.countable_range fun q : ℕ × ℕ => 2 * div2 (fn130 q.1) ^ q.2)] with μ hμ
    have := NNReal.tendsto_coe.2 (tendsto_eq_gt3 hU hU' hg fun n k e => hμ ⟨(n, k), e.symm⟩)
    simpa using (this.const_sub ((U.indicator g μ : ℝ≥0) : ℝ)).pow 2

theorem aux489 (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : AdmissibleWt p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ NSGeneralPosition2.ParMemStruct p η Λ ∧ (∀ l ∈ Λ, window η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • windowInd η l) μ : ℝ) ^ 2 ∂restrictIcoOne p < ε := by
  obtain ⟨n, ofCoords, close⟩ := ((tendsto_atTop_zero2.eventually_lt_const hε).and
    ((tendsto_eq_gt_integral_zero hU hU' hg hg').eventually_lt_const hε)).exists
  exact ⟨fn130 n, eq5 p U (fn130 n), ofCoords, parMem (zero_lt18 n) (lt_one_div n) hp hU',
    fun _ => window_subset, close⟩

end CoreLib.JetTheory.ImpIdemMul
