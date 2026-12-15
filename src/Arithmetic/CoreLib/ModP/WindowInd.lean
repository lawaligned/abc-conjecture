module

public import Arithmetic.CoreLib.ModP.Fbar
import Arithmetic.CoreLib.ModP.StructDivToEqEqEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)
def upperEnd (η l : ℝ) : ℝ := l * (1 + η / 2)
def logRatio (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))
def window (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (upperEnd η l)
def fn109 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def upperEndToNNRealDef (η l : ℝ) : ℝ≥0 := (upperEnd η l).toNNReal
def fn235 (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (upperEnd η l - μ) (2 * μ - 2 * lo η l)).toNNReal
def windowInd (η l : ℝ) : ℝ → ℝ≥0 := (window η l).indicator 1
structure Struct39 (p : ℕ) (η l : ℝ) : Prop where
  le20 : 7 ≤ p
  zeroLt6 : 0 < η
  ltOneDiv : η < 1 / 4
  field51 : 2 ≤ l
  lp : 2 * l ≤ p

variable {p : ℕ} [Fact p.Prime]
private theorem Struct39.divLe {η l : ℝ} (h : Struct39 p η l) : 15 / 16 * l ≤ lo η l := by
  rw [lo]; nlinarith [h.ltOneDiv, h.field51]
private theorem Struct39.lt_upperEnd {η l : ℝ} (h : Struct39 p η l) : lo η l < upperEnd η l := by
  rw [lo, upperEnd]; nlinarith [h.zeroLt6, h.field51]
private theorem Struct39.upperEnd_le_mul {η l : ℝ} (h : Struct39 p η l) : upperEnd η l ≤ 9 / 8 * l := by
  rw [upperEnd]; nlinarith [h.ltOneDiv, h.field51]
theorem Struct39.window_subset_ico_one {η l : ℝ} (h : Struct39 p η l) : window η l ⊆ Set.Ico 1 (p : ℝ) := fun _ hμ =>
  ⟨by linarith [hμ.1, h.divLe, h.field51], by linarith [hμ.2, h.upperEnd_le_mul, h.field51, h.lp]⟩
theorem admissibleWt_windowInd (η l : ℝ) : AdmissibleWt p (windowInd η l) := (AdmissibleWt.const 1).indicator2 measurableSet_Ioo
theorem admissibleWt3 (η l : ℝ) : AdmissibleWt p (fn235 η l) := by
  refine ⟨by unfold fn235; fun_prop, (upperEnd η l).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_mono ((min_le_left _ _).trans (by linarith [hμ.1]))
private theorem Struct39.integral_window_restrictIco_eq {η l : ℝ} (h : Struct39 p η l) (f : ℝ → ℝ) :
    ∫ μ in window η l, f μ ∂restrictIcoOne p = ∫ μ in lo η l..upperEnd η l, μ⁻¹ * f μ := by
  have field91 : MeasurableSet (window η l) := measurableSet_Ioo
  rw [restrictIcoOne, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _ field91,
    Measure.restrict_restrict field91, Set.inter_eq_left.2 h.window_subset_ico_one, intervalIntegral.integral_of_le h.lt_upperEnd.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun field91 fun μ hμ => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (zero_le_one.trans (h.window_subset_ico_one hμ).1)), smul_eq_mul]
private theorem Struct39.integral_pow_add_one {η l : ℝ} (h : Struct39 p η l) (n : ℕ) :
    ∫ μ, μ ^ (n + 1) * (windowInd η l μ : ℝ) ∂restrictIcoOne p = (upperEnd η l ^ (n + 1) - lo η l ^ (n + 1)) / (n + 1) := by
  have ind : (fun μ => μ ^ (n + 1) * (windowInd η l μ : ℝ)) = (window η l).indicator fun μ => μ ^ (n + 1) := by
    funext μ
    by_cases hμ : μ ∈ window η l <;> simp [windowInd, hμ]
  rw [ind, integral_indicator (s := window η l) measurableSet_Ioo, h.integral_window_restrictIco_eq, ← integral_pow]
  refine intervalIntegral.integral_congr fun μ hμ => ?_
  rw [Set.uIcc_of_le h.lt_upperEnd.le] at hμ
  have : μ ≠ 0 := by linarith [hμ.1, h.divLe, h.field51]
  rw [pow_succ', inv_mul_cancel_left₀ this]
theorem Struct39.integral_windowInd_eq_logRatio_integral {η l : ℝ} (h : Struct39 p η l) : ∫ μ, (windowInd η l μ : ℝ) ∂restrictIcoOne p = logRatio η ∧
    ∫ μ, μ * (windowInd η l μ : ℝ) ∂restrictIcoOne p = upperEnd η l - lo η l ∧
    ∫ μ, μ ^ 2 * (windowInd η l μ : ℝ) ∂restrictIcoOne p = (upperEnd η l ^ 2 - lo η l ^ 2) / 2 := by
  refine ⟨?_, by simpa using h.integral_pow_add_one 0, by simpa [one_add_one_eq_two] using h.integral_pow_add_one 1⟩
  have ind : (fun μ => (windowInd η l μ : ℝ)) = (window η l).indicator fun _ => 1 := by
    funext μ
    by_cases hμ : μ ∈ window η l <;> simp [windowInd, hμ]
  have pos : 0 < lo η l := by linarith [h.divLe, h.field51]
  rw [ind, integral_indicator (s := window η l) measurableSet_Ioo, h.integral_window_restrictIco_eq]
  simp only [mul_one]
  rw [integral_inv_of_pos pos (pos.trans h.lt_upperEnd), upperEnd, lo, mul_div_mul_left _ _ (by linarith [h.field51]), logRatio]
theorem Struct39.le201 {η l : ℝ} (h : Struct39 p η l) (μ : ℝ) :
    (fn235 η l μ : ℝ) ≤ η * l / 2 ∧ (0 < fn235 η l μ ↔ μ ∈ window η l) := by
  constructor
  · have h₁ := min_le_left (upperEnd η l - μ) (2 * μ - 2 * lo η l)
    have h₂ := min_le_right (upperEnd η l - μ) (2 * μ - 2 * lo η l)
    rw [fn235, Real.coe_toNNReal']
    refine max_le ?_ (by nlinarith [h.zeroLt6, h.field51])
    simp only [upperEnd, lo] at h₁ h₂ ⊢
    linarith
  · rw [fn235, Real.toNNReal_pos, lt_min_iff]
    exact ⟨fun e => ⟨by linarith [e.2], by linarith [e.1]⟩, fun e => ⟨by linarith [e.2], by linarith [e.1]⟩⟩
theorem Struct39.logRatio_le {η l : ℝ} (h : Struct39 p η l) : η / 2 ≤ logRatio η ∧ logRatio η ≤ η ∧ Real.exp (logRatio η) ≤ 1 + η := by
  have h₀ := h.zeroLt6
  have h₁ : 0 < 1 - η / 4 := by linarith [h.ltOneDiv]
  have pos : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have le : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ h₁]; nlinarith [h.ltOneDiv]
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos), (Real.log_le_sub_one_of_pos pos).trans (by linarith),
    by rwa [logRatio, Real.exp_log pos]⟩
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [h.ltOneDiv]
private theorem max_sub_zero_pow {l x : ℝ} (hl : 0 < l) : (max (l - x) 0) ^ 2 ≤ l ^ 2 * Real.exp (-2 * x / l) := by
  have h₁ : l - x ≤ l * Real.exp (-x / l) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x / l)) hl.le
    rwa [mul_add, mul_div_cancel₀ _ hl.ne', mul_one, neg_add_eq_sub] at this
  rw [show -2 * x / l = (2 : ℕ) * (-x / l) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le h₁ (by positivity)) 2
theorem Struct39.integral_window_max_sub {η l : ℝ} (h : Struct39 p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in window η l, (max (l - ρ * fn235 η l μ) 0) ^ 2 ∂restrictIcoOne p ≤ l ^ 2 / ρ := by
  have hl : 0 < l := by linarith [h.field51]
  have hlo : 0 < lo η l := by linarith [h.divLe]
  have h6 : 0 < ρ := zero_lt_one.trans_le hρ
  let E₁ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (upperEnd η l - μ)) / l)
  let E₂ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (2 * μ - 2 * lo η l)) / l)
  have deriv : ∀ μ, HasDerivAt (fun μ => l / (2 * ρ) * E₁ μ - l / (4 * ρ) * E₂ μ) (E₁ μ + E₂ μ) μ := fun μ => by
    have d₁ := (((((hasDerivAt_id μ).const_sub (upperEnd η l)).const_mul ρ).const_mul (-2)).div_const l).exp
    have d₂ := ((((((hasDerivAt_id μ).const_mul 2).sub_const (2 * lo η l)).const_mul ρ).const_mul (-2)).div_const
      l).exp
    refine ((d₁.const_mul (l / (2 * ρ))).sub (d₂.const_mul (l / (4 * ρ)))).congr_deriv ?_
    simp only [E₁, E₂, id]
    field_simp
    ring
  have cont : Continuous fun μ => E₁ μ + E₂ μ := by fun_prop
  have bound : ∀ μ ∈ Set.Icc (lo η l) (upperEnd η l),
      μ⁻¹ * (max (l - ρ * fn235 η l μ) 0) ^ 2 ≤ (lo η l)⁻¹ * l ^ 2 * (E₁ μ + E₂ μ) := fun μ hμ => by
    rw [mul_assoc]
    refine mul_le_mul (inv_anti₀ hlo hμ.1) ((max_sub_zero_pow hl).trans ?_) (sq_nonneg _) (by positivity)
    rw [fn235, Real.coe_toNNReal _ (le_min (by linarith [hμ.2]) (by linarith [hμ.1]))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    rcases min_choice (upperEnd η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
    exacts [le_add_of_nonneg_right (Real.exp_pos _).le, le_add_of_nonneg_left (Real.exp_pos _).le]
  have int : IntervalIntegrable (fun μ => μ⁻¹ * (max (l - ρ * fn235 η l μ) 0) ^ 2) volume (lo η l) (upperEnd η l) := by
    refine (ContinuousOn.mul (continuousOn_inv₀.mono fun μ hμ => ?_) (by unfold fn235; fun_prop)).intervalIntegrable
    rw [Set.uIcc_of_le h.lt_upperEnd.le] at hμ
    exact (hlo.trans_le hμ.1).ne'
  rw [h.integral_window_restrictIco_eq]
  refine (intervalIntegral.integral_mono_on h.lt_upperEnd.le int
    ((cont.const_mul _).intervalIntegrable _ _) bound).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun μ _ => deriv μ)
    (cont.intervalIntegrable _ _)]
  have e₁ : E₁ (upperEnd η l) = 1 := by simp [E₁]
  have e₂ : E₂ (lo η l) = 1 := by simp [E₂]
  have p₁ : 0 ≤ l / (2 * ρ) * E₁ (lo η l) := by positivity
  have p₂ : 0 ≤ l / (4 * ρ) * E₂ (upperEnd η l) := by positivity
  calc _ ≤ (lo η l)⁻¹ * l ^ 2 * (l / (2 * ρ) + l / (4 * ρ)) := by
        rw [e₁, e₂]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = l ^ 2 / ρ * (3 / 4 * l / lo η l) := by field_simp; ring
    _ ≤ l ^ 2 / ρ := mul_le_of_le_one_right (by positivity) ((div_le_one hlo).2 (by linarith [h.divLe]))

namespace FinSystemZeroFbarMassTotalOf
variable {M : FinSystem.{0} (Fbar p)} (B : FinSystemZeroFbarMassTotalOf p M) {d d' : Vec p} (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ)
include hd hγ
theorem eqGt_eq_gt_absInfty_eq_eqGt (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F) (hy : ∀ v ∈ N, B.IsFinCovecImpNe (y v)) (s) :
    eqGtEq5 p N (fun v => B.F γ (absInftyEq3 p d d' v) ⊞₂ y v) s = eqGtEq5 p N (fun v => B.F γ (absInftyEq3 p d d' v)) s ⊞₂ eqGtEq5 p N y s ∧
    inner_ (eqGtEq5 p N (fun v => B.F γ (absInftyEq3 p d d' v)) s) (eqGtEq5 p N y s) = 0 := by
  obtain ⟨B', -, aux25, e⟩ := NSStructStructStruct.eq550 B hd
  have hy' := fun v fn94 => aux25 _ (hy v fn94)
  simp only [e γ hγ]
  rw [NSStructStructStruct.eqGt_mulSum_eq B' N s hγ, inner__eq_inner_]
  exact ⟨NSStructStructStruct.eqGt26 B' N s hy' hγ, (NSStructStructStruct.struct_divTo_eqEq_eq N s hγ).inner__field_eq_zero B' (B'.coneClosed_abs_isFin.fib N y s hy')⟩
theorem eqGt_eq_gt_add_absInfty_eq_eqGt {γ' : ℝ → ℝ≥0} (hγ' : AdmissibleWt p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) (N : Finset (OnePoint (ZMod p))) (s) :
    eqGtEq5 p N (fun v => B.F (γ + γ') (absInftyEq3 p d d' v)) s =
      eqGtEq5 p N (fun v => B.F γ (absInftyEq3 p d d' v)) s ⊞₂ eqGtEq5 p N (fun v => B.F γ' (absInftyEq3 p d d' v)) s := by
  obtain ⟨B', -, -, e⟩ := NSStructStructStruct.eq550 B hd
  simp only [e γ hγ, e γ' hγ', e _ (hγ.add hγ')]
  rw [NSStructStructStruct.eqGt_mulSum_eq B' N s hγ, NSStructStructStruct.eqGt_mulSum_eq B' N s hγ', NSStructStructStruct.eqGt_mulSum_eq B' N s (hγ.add hγ'), NSStructStructStruct.add_eq19 B' N s hγ hγ' h0]
theorem eqGt_eq_gt_absInfty (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t} (hst : s ≠ t) :
    eqGtEq5 p N (fun v => B.F γ (absInftyEq3 p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (absInftyEq3 p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (absInftyEq3 p d d' t) := by
  obtain ⟨B', -, -, e⟩ := NSStructStructStruct.eq550 B hd
  have struct_divTo_eqEq_eq := NSStructStructStruct.struct_divTo_eqEq_eq N s hγ
  have r := fun μ (hμ : μ ∈ Set.Ico (1 : ℝ) p) => NSStructStructStruct.eqEq_eq_abs_ne N s hμ.1 (h μ hμ)
  have h₁ : AdmissibleWt p fun μ => N.card * γ μ - μ.toNNReal := (hγ.smul N.card).aux36 measurable_real_toNNReal
  have h₂ : AdmissibleWt p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    AdmissibleWt.fn177.indicator2 (hγ.1 (measurableSet_singleton 0).compl)
  simp only [e γ hγ]
  rw [e _ h₁, e _ h₂, NSStructStructStruct.eqGt_mulSum_eq B' N s hγ, NSStructStructStruct.fn126, struct_divTo_eqEq_eq.field_eq_mulSum_add B' hst fun u hu _ μ hμ => (r μ hμ).2.1 u hu]
  congr 1
  · exact NSStructStructStruct.eq323 B' (struct_divTo_eqEq_eq.base.add (struct_divTo_eqEq_eq.field32 s)) h₁ (absInfty_ne_zero2 s) fun μ hμ => (r μ hμ).2.2
  · exact NSStructStructStruct.eq323 B' (struct_divTo_eqEq_eq.base.add (struct_divTo_eqEq_eq.field32 t)) h₂ (absInfty_ne_zero2 t) fun μ hμ => by
      rw [Pi.add_apply, (r μ hμ).1, (r μ hμ).2.1 t hst.symm, add_zero]
end FinSystemZeroFbarMassTotalOf
theorem nrm_eqGt_eq_gt_of_exists (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, AdmissibleWt p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : FinSystem.{0} (Fbar p)) (B : FinSystemZeroFbarMassTotalOf p M) (d d' : Vec p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, AdmissibleWt p γ → ∀ s, nrm (eqGtEq5 p N (fun v => B.F γ (absInftyEq3 p d d' v)) s) ^ 2 = ∫ μ, Q μ (γ μ) ∂B.m := by
  refine ⟨fun μ τ => NSStructStructStruct.mulAddSum (NSStructStructStruct.hom (NSStructStructStruct.eqEq16 N) (fun _ => τ) μ)
    fun t => NSStructStructStruct.hom (NSStructStructStruct.field32 N OnePoint.infty t) (fun _ => τ) μ, fun μ => ?_,
    fun γ hγ m _ hm => (NSStructStructStruct.struct_divTo_eqEq_eq N _ hγ).integrable_eq_gt_mulAdd hm, fun M B d d' hd γ hγ s => ?_⟩
  · simp [NSStructStructStruct.mulAddSum, (NSStructStructStruct.zeroEq_card_eqEq N).eq_zero37, (NSStructStructStruct.zeroEq_card_field N _ _).eq_zero37]
  · obtain ⟨B', hm, -, e⟩ := NSStructStructStruct.eq550 B hd
    simp only [e γ hγ]
    rw [NSStructStructStruct.nrm_eqGt_eq_nrm N s OnePoint.infty, NSStructStructStruct.eqGt_mulSum_eq B' N _ hγ, NSStructStructStruct.fn126, (NSStructStructStruct.struct_divTo_eqEq_eq N _ hγ).nrm_field_pow_eq, hm]
    rfl
private theorem Struct39.add_le_add11 {η l : ℝ} (h : Struct39 p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {x h6 g₂ : ℝ≥0}
    (hx : x = NSStructStructStruct.hom (NSStructStructStruct.eqEq16 (zeroFinsetZMod p)) (fun _ => l.toNNReal) μ)
    (h₆ : h6 = NSStructStructStruct.hom (NSStructStructStruct.field32 (zeroFinsetZMod p) (6 : ZMod p) (6 : ZMod p)) (fun _ => l.toNNReal) μ)
    (h₂ : g₂ = NSStructStructStruct.hom (NSStructStructStruct.field32 (zeroFinsetZMod p) (6 : ZMod p) (2 : ZMod p)) (fun _ => l.toNNReal) μ) :
    x + g₂ ≤ fn109 η l ∧ x + h6 - fn109 η l = fn235 η l μ ∧ (x + h6 + (x + g₂) : ℝ) = 3 * l := by
  have hl : 0 < l := by linarith [h.field51]
  have pos : 0 < μ := zero_lt_one.trans_le hμ.1
  set ω : ℝ≥0 := l.toNNReal / μ.toNNReal
  have hω : μ * ω = l := by rw [NSStructStructStruct.div_toNNReal_ge_zero pos.le, Real.coe_toNNReal l hl.le]; field_simp
  have hθ : (fn109 η l : ℝ) = 3 * l - upperEnd η l := by
    rw [fn109, Real.coe_toNNReal _ (by nlinarith [h.ltOneDiv]), upperEnd]; ring
  have h8 : (fn109 η l : ℝ) = 2 * lo η l := by rw [hθ, upperEnd, lo]; ring
  have ex : (x : ℝ) = (3 * l - μ * eqGtAbbrev (zeroFinsetZMod p) ω) / 2 := by
    rw [hx, NSStructStructStruct.eq_mul_div_toNNReal pos.le, NSStructStructStruct.eqEq_eq_card_mul, NSStructStructStruct.zeroFinset_card_eq h.le20]
    change μ * (((3 : ℕ) * ω - eqGtAbbrev (zeroFinsetZMod p) ω) / 2) = _
    push_cast
    linarith
  have eg : (h6 + g₂ : ℝ) = μ * eqGtAbbrev (zeroFinsetZMod p) ω := by
    rw [h₆, h₂, NSStructStructStruct.eq_mul_div_toNNReal pos.le, NSStructStructStruct.eq_mul_div_toNNReal pos.le, ← mul_add, ← NNReal.coe_add, (NSStructStructStruct.field_zeroFinset_zMod_eq h.le20 ω).1]
  have hlo := h.divLe
  have hhi := h.upperEnd_le_mul
  have nn : 0 ≤ μ * eqGtAbbrev (zeroFinsetZMod p) ω := by positivity
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, fn235, Real.coe_toNNReal', NNReal.coe_sub_def, NNReal.coe_add,
    NNReal.coe_add]
  refine and_assoc.1 ⟨?_, by linarith⟩
  by_cases window : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · have w := NSStructStructStruct.field147 h.le20 window.1 window.2 (6 : ZMod p)
    have e₂ : (g₂ : ℝ) = 0 := by
      simp [h₂, NSStructStructStruct.hom, ω, (NSStructStructStruct.field_eq_zero_of_field_eq _ _ _ fun _ => w.2).2 _ (NSStructStructStruct.zMod_onePoint_zMod_ne h.le20).symm]
    have gp : μ * eqGtAbbrev (zeroFinsetZMod p) ω = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [w.1, mul_min_of_nonneg _ _ pos.le, ← hω]
      congr 1 <;> ring
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total (3 * l - 2 * μ) (4 * μ - 3 * l) with c | c
    · rw [min_eq_left c] at gp
      rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right c] at gp
      rw [min_eq_right (by linarith)]
      linarith
  · have w := NSStructStructStruct.mul_eqGt_zeroFinset_le h.le20 (ω := ω) (by nlinarith [hμ.2, h.field51, ω.coe_nonneg])
      (by nlinarith [hμ.1, h.lp, ω.coe_nonneg]) window
    have gp : 5 * (μ * eqGtAbbrev (zeroFinsetZMod p) ω) ≤ 3 * l := by nlinarith
    refine ⟨by linarith [h6.coe_nonneg], ?_⟩
    rw [max_eq_right (by linarith [g₂.coe_nonneg]), max_eq_right]
    rcases not_and_or.1 window with c | c
    · exact (min_le_left _ _).trans (by nlinarith [not_lt.1 c])
    · exact (min_le_right _ _).trans (by nlinarith [not_lt.1 c])
theorem eqGt_zeroFinset_eq_gt {η l : ℝ} (h : Struct39 p η l) : ∃ h6 h8 : ℝ → ℝ≥0, AdmissibleWt p h6 ∧ AdmissibleWt p h8 ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, h8 μ ≤ fn109 η l ∧ h6 μ - fn109 η l = fn235 η l μ ∧ (h6 μ + h8 μ : ℝ) = 3 * l) ∧
    ∀ (M : FinSystem.{0} (Fbar p)) (B : FinSystemZeroFbarMassTotalOf p M) (d d' : Vec p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        eqGtEq5 p (zeroFinsetZMod p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (absInftyEq3 p d d' v)) (6 : ZMod p) =
          B.F (S.indicator h6) (absInftyEq3 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h8) (absInftyEq3 p d d' (2 : ZMod p)) := by
  have hc : AdmissibleWt p fun _ => l.toNNReal := .const _
  have struct_divTo_eqEq_eq := NSStructStructStruct.struct_divTo_eqEq_eq (zeroFinsetZMod p) (6 : ZMod p) hc
  have hp := struct_divTo_eqEq_eq.base.add (struct_divTo_eqEq_eq.field32 (6 : ZMod p))
  have hm := struct_divTo_eqEq_eq.base.add (struct_divTo_eqEq_eq.field32 (2 : ZMod p))
  refine ⟨_, _, hp, hm, fun μ hμ => h.add_le_add11 hμ rfl rfl rfl, fun M B d d' hd S hS => ?_⟩
  obtain ⟨B', -, -, e⟩ := NSStructStructStruct.eq550 B hd
  simp only [e _ (hc.indicator2 hS)]
  rw [e _ (hp.indicator2 hS), e _ (hm.indicator2 hS), NSStructStructStruct.eqGt_mulSum_eq B' _ _ (hc.indicator2 hS), NSStructStructStruct.fn126,
    (NSStructStructStruct.struct_divTo_eqEq_eq _ _ (hc.indicator2 hS)).field_eq_mulSum_add B' (NSStructStructStruct.zMod_onePoint_zMod_ne h.le20)
      fun u h₆ h₂ μ _ => by simp [NSStructStructStruct.hom, (NSStructStructStruct.field_zeroFinset_zMod_eq h.le20 _).2 u h₆ h₂]]
  simp only [(NSStructStructStruct.zeroEq_card_eqEq _).indicator_eq_indicator, (NSStructStructStruct.zeroEq_card_field _ _ _).indicator_eq_indicator, ← Set.indicator_add']

end CoreLib.ModP
