module
public import Arithmetic.CoreLib.ModP.ParMemStruct
import Arithmetic.CoreLib.JetTheory.SumMemSmulWindowInd
import Arithmetic.CoreLib.ModP.AdmissibleWt

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open ModP ImpIdemMul

def iooDivDef (p : ℕ) : Set ℝ := Set.Ioo 2 (p / 2)
def AdmissibleWtAndNot_mem (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := AdmissibleWt p γ ∧ ∀ μ ∉ iooDivDef p, γ μ = 0
def fn231 (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def iooDivIndicatorOne (p : ℕ) : ℝ → ℝ≥0 := (iooDivDef p).indicator 1
def integralMulRestrictIco (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂restrictIcoOne p
def integralRestrictIcoDef (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂restrictIcoOne p
def integralSubPow (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂restrictIcoOne p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}

theorem AdmissibleWtAndNot_mem.trivObj : AdmissibleWtAndNot_mem p 0 := ⟨NSGeneralPosition2.admissibleWt_zero, fun _ _ => rfl⟩
theorem AdmissibleWtAndNot_mem.add (h : AdmissibleWtAndNot_mem p γ) (h' : AdmissibleWtAndNot_mem p γ') : AdmissibleWtAndNot_mem p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by rw [Pi.add_apply, h.2 μ hμ, h'.2 μ hμ, add_zero]⟩
theorem AdmissibleWtAndNot_mem.smul (h : AdmissibleWtAndNot_mem p γ) (c : ℝ≥0) : AdmissibleWtAndNot_mem p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by rw [Pi.smul_apply, h.2 μ hμ, smul_zero]⟩
theorem AdmissibleWtAndNot_mem.aux36 (h : AdmissibleWtAndNot_mem p γ) (h' : Measurable γ') : AdmissibleWtAndNot_mem p (γ - γ') :=
  ⟨h.1.aux36 h', fun μ hμ => by rw [Pi.sub_apply, h.2 μ hμ, zero_tsub]⟩
theorem AdmissibleWtAndNot_mem.aux16 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, AdmissibleWtAndNot_mem p (f i)) : AdmissibleWtAndNot_mem p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => AdmissibleWtAndNot_mem.add) AdmissibleWtAndNot_mem.trivObj h
private theorem admissibleWt_indicator (h : AdmissibleWt p γ) (hU : MeasurableSet U) (hU' : U ⊆ iooDivDef p) : AdmissibleWtAndNot_mem p (U.indicator γ) :=
  ⟨h.indicator2 hU, fun _ hμ => Set.indicator_of_notMem (fun h => hμ (hU' h)) _⟩
theorem admissibleWt_iooDiv : AdmissibleWtAndNot_mem p (iooDivIndicatorOne p) := admissibleWt_indicator NSGeneralPosition2.admissibleWt_one measurableSet_Ioo le_rfl
theorem admissibleWt_windowInd3 (h : window η l ⊆ iooDivDef p) : AdmissibleWtAndNot_mem p (windowInd η l) := admissibleWt_indicator NSGeneralPosition2.admissibleWt_one measurableSet_Ioo h
theorem admissibleWt6 (hU : MeasurableSet U) (h : U ⊆ iooDivDef p) : AdmissibleWtAndNot_mem p (fn231 U) := admissibleWt_indicator AdmissibleWt.fn177 hU h
theorem integralSub_eq_integralMul_add (h : AdmissibleWt p γ) (h' : AdmissibleWt p γ') : integralSubPow p γ γ' = integralMulRestrictIco p γ γ + integralMulRestrictIco p γ' γ' - 2 * integralMulRestrictIco p γ γ' :=
  h.integral_sub_pow restrictIco_ico_one_eq_zero h'
theorem integralMul_add_eq_integralMul (h : AdmissibleWt p γ) (h' : AdmissibleWt p γ') {δ : ℝ → ℝ≥0} (hδ : AdmissibleWt p δ) :
    integralMulRestrictIco p δ (γ + γ') = integralMulRestrictIco p δ γ + integralMulRestrictIco p δ γ' := by
  refine .trans ?_ (integral_add ((hδ.mul h).integrable7 restrictIco_ico_one_eq_zero) ((hδ.mul h').integrable7 restrictIco_ico_one_eq_zero))
  simp only [integralMulRestrictIco, Pi.add_apply, NNReal.coe_add, mul_add]

omit [Fact p.Prime] in
private theorem integrable_eq_gt_sub_pow_restrictIco (h : AdmissibleWt p γ) (h' : AdmissibleWt p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (restrictIcoOne p) :=
  ((h.memLp5 restrictIco_ico_one_eq_zero).sub (h'.memLp5 restrictIco_ico_one_eq_zero)).integrable_sq
private theorem integralSub_le_mul_integralSub (h : AdmissibleWt p γ) (h' : AdmissibleWt p γ') {δ : ℝ → ℝ≥0} (hδ : AdmissibleWt p δ) :
    integralSubPow p γ γ' ≤ 2 * integralSubPow p γ δ + 2 * integralSubPow p δ γ' := by
  have i₁ := (integrable_eq_gt_sub_pow_restrictIco h hδ).const_mul 2
  have i₂ := (integrable_eq_gt_sub_pow_restrictIco hδ h').const_mul 2
  rw [integralSubPow, integralSubPow, integralSubPow, ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  refine integral_mono (integrable_eq_gt_sub_pow_restrictIco h h') (i₁.add i₂) fun μ => ?_
  simp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]

set_option linter.unusedSectionVars false in
theorem struct_and_eq_and (hp : 7 ≤ p) {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ p / 2) (short : 5 * b < 6 * a) :
    ∃ η l, ModP.Struct39 p η l ∧ lo η l = a ∧ upperEnd η l = b := by
  have pos : 0 < 2 * a + b := by linarith
  have h6 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by
    rw [lo]
    field_simp
    ring
  have h8 : upperEnd (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by
    rw [upperEnd]
    field_simp
    ring
  refine ⟨_, _, struct17 hp (div_pos (by linarith) pos) ?_ (by linarith) ⟨h6.symm ▸ ha, h8.symm ▸ hb⟩, h6, h8⟩
  rw [div_lt_iff₀ pos]
  linarith

private theorem ge_zero_continuous_and (h : AdmissibleWtAndNot_mem p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ AdmissibleWt p g ∧ integralSubPow p γ ((iooDivDef p).indicator g) ≤ ε := by
  have two : ENNReal.ofReal 2 = 2 := by simp
  obtain ⟨f, close, mem⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (two.symm ▸ h.1.memLp5 (restrictIco_ico_one_eq_zero (p := p))) hε
  have cont : Continuous fun μ => (f μ).toNNReal := continuous_real_toNNReal.comp f.continuous
  have field44 : AdmissibleWt p fun μ => (f μ).toNNReal := ⟨cont.measurable, ‖f‖.toNNReal, by
    rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal (f.apply_le_norm μ)⟩
  refine ⟨_, cont, field44, le_trans ?_ close⟩
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine integral_mono (integrable_eq_gt_sub_pow_restrictIco h.1 (field44.indicator2 measurableSet_Ioo))
    ((h.1.memLp5 restrictIco_ico_one_eq_zero).sub (two ▸ mem)).integrable_sq fun μ => ?_
  by_cases hμ : μ ∈ iooDivDef p
  · simp only [Set.indicator_of_mem hμ, Real.coe_toNNReal']
    rcases le_total (f μ) 0 with neg | pos
    · rw [max_eq_right neg]
      nlinarith [(γ μ).coe_nonneg]
    · rw [max_eq_left pos]
  · simp only [Set.indicator_of_notMem hμ, h.2 μ hμ, sub_self]
    simpa using sq_nonneg (f μ)

theorem struct_and_window_subset (hp : 7 ≤ p) (h : AdmissibleWtAndNot_mem p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0), (∀ i, ModP.Struct39 p (η i) (l i) ∧ window (η i) (l i) ⊆ iooDivDef p) ∧
      integralSubPow p γ (∑ i, c i • windowInd (η i) (l i)) < ε := by
  obtain ⟨g, cont, field44, close⟩ := ge_zero_continuous_and h (ε := ε / 4) (by linarith)
  obtain ⟨η, Λ, -, eq57, sub, close'⟩ :=
    aux489 (U := iooDivDef p) hp isOpen_Ioo le_rfl cont field44 (ε := ε / 4) (by linarith)
  refine ⟨Λ.card, fun _ => η, fun i => Λ.equivFin.symm i, fun i => g (lo η (Λ.equivFin.symm i)),
    fun i => ⟨eq57.par _ (Λ.equivFin.symm i).2, sub _ (Λ.equivFin.symm i).2⟩, ?_⟩
  rw [Λ.equivFin.symm.sum_comp fun l : Λ => g (lo η l) • windowInd η l,
    Finset.sum_coe_sort Λ fun l => g (lo η l) • windowInd η l]
  have := integralSub_le_mul_integralSub h.1 (NSGeneralPosition2.admissibleWt_sum_mem (s := Λ) fun l _ => (admissibleWt_windowInd η l).smul (g (lo η l)))
    (field44.indicator2 (I := iooDivDef p) measurableSet_Ioo)
  change integralSubPow p _ _ < _ at close'
  linarith

theorem lt_and_parMem_and (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ iooDivDef p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ NSGeneralPosition2.ParMemStruct p η Λ ∧ (∀ l ∈ Λ, window η l ⊆ U) ∧
      integralSubPow p (fn231 U) (∑ l ∈ Λ, (lo η l).toNNReal • windowInd η l) < ε :=
  aux489 hp hU h continuous_real_toNNReal AdmissibleWt.fn177 hε

omit [Fact p.Prime] in
private theorem eq_sum_mem_mul {Λ : Finset ℝ} (h : NSGeneralPosition2.ParMemStruct p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ window η l, f μ = F l μ) (off : ∀ μ, (∀ l ∈ Λ, μ ∉ window η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * windowInd η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ window η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [on l hl μ hμ, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [windowInd, Set.indicator_of_notMem fun hμ' => e (NSGeneralPosition2.eq87 h.field101 hl' hl hμ' hμ)]]
    simp [windowInd, hμ]
  · rw [off μ fun l hl h => hμ ⟨l, hl, h⟩]
    exact (Finset.sum_eq_zero fun l hl => by simp [windowInd, Set.indicator_of_notMem fun h => hμ ⟨l, hl, h⟩]).symm
private theorem mem_window_eq {Λ : Finset ℝ} (h : NSGeneralPosition2.ParMemStruct p η Λ) (hl : l ∈ Λ) {μ : ℝ} (hμ : μ ∈ window η l) :
    (fn231 (⋃ l ∈ Λ, window η l) μ : ℝ) = μ := by
  rw [fn231, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩),
    Real.coe_toNNReal _ (zero_le_one.trans ((h.par l hl).window_subset_ico_one hμ).1)]
private theorem mem_window_eq_zero {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ window η l) :
    fn231 (⋃ l ∈ Λ, window η l) μ = 0 := Set.indicator_of_notMem (by simpa using hμ) _
omit [Fact p.Prime] in
private theorem integrable_eq_gt_pow_mul_windowInd_restrictIco (n : ℕ) : Integrable (fun μ => μ ^ n * (windowInd η l μ : ℝ)) (restrictIcoOne p) := by
  have : (fun μ => μ ^ n * (windowInd η l μ : ℝ)) = (window η l).indicator fun μ => μ ^ n := by
    funext μ
    by_cases hμ : μ ∈ window η l <;> simp [windowInd, hμ]
  rw [this, window, integrable_indicator_iff measurableSet_Ioo]
  exact (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem integralMul_mem_window_mem {Λ : Finset ℝ} (h : NSGeneralPosition2.ParMemStruct p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, upperEnd η l ≤ lam) :
    integralMulRestrictIco p (fn231 (⋃ l ∈ Λ, window η l)) (fn231 (⋃ l ∈ Λ, window η l)) = ∑ l ∈ Λ, (upperEnd η l ^ 2 - lo η l ^ 2) / 2 ∧
    integralRestrictIcoDef p (fn231 (⋃ l ∈ Λ, window η l)) = ∑ l ∈ Λ, (upperEnd η l - lo η l) ∧
    integralSubPow p (fn231 (⋃ l ∈ Λ, window η l)) (∑ l ∈ Λ, (lo η l).toNNReal • windowInd η l) ≤ (η * lam) ^ 2 * (Λ.card * logRatio η) := by
  refine ⟨?_, ?_, ?_⟩
  · have parts := eq_sum_mem_mul h (f := fun μ => fn231 (⋃ l ∈ Λ, window η l) μ * fn231 (⋃ l ∈ Λ, window η l) μ)
      (F := fun _ μ => μ ^ 2) (fun l hl μ hμ => by rw [mem_window_eq h hl hμ, sq]) fun μ hμ => by
        simp [mem_window_eq_zero hμ]
    rw [integralMulRestrictIco, funext parts, integral_finsetSum _ fun l _ => integrable_eq_gt_pow_mul_windowInd_restrictIco 2]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).integral_windowInd_eq_logRatio_integral.2.2
  · have parts := eq_sum_mem_mul h (f := fun μ => fn231 (⋃ l ∈ Λ, window η l) μ) (F := fun _ μ => μ)
      (fun l hl μ hμ => mem_window_eq h hl hμ) fun μ hμ => by simp [mem_window_eq_zero hμ]
    rw [integralRestrictIcoDef, funext parts, integral_finsetSum _ fun l _ => by simpa using integrable_eq_gt_pow_mul_windowInd_restrictIco 1]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).integral_windowInd_eq_logRatio_integral.2.1
  · have int : ∀ l ∈ Λ, Integrable (fun μ => (η * lam) ^ 2 * (windowInd η l μ : ℝ)) (restrictIcoOne p) := fun l _ =>
      ((admissibleWt_windowInd η l).integrable7 restrictIco_ico_one_eq_zero).const_mul _
    have total : ∫ μ, ∑ l ∈ Λ, (η * lam) ^ 2 * (windowInd η l μ : ℝ) ∂restrictIcoOne p = (η * lam) ^ 2 * (Λ.card * logRatio η) := by
      rw [integral_finsetSum _ int, Finset.sum_congr rfl fun l hl => by
        rw [integral_const_mul, (h.par l hl).integral_windowInd_eq_logRatio_integral.1], Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    rw [← total]
    refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (integrable_finsetSum _ int)
      (.of_forall fun μ => ?_)
    have parts := eq_sum_mem_mul h (F := fun l μ => (μ - (lo η l).toNNReal) ^ 2)
      (f := fun μ => (fn231 (⋃ l ∈ Λ, window η l) μ - (∑ l ∈ Λ, (lo η l).toNNReal • windowInd η l) μ) ^ 2)
      (fun l hl μ hμ => by rw [mem_window_eq h hl hμ, sum_mem_smul_windowInd_eq h.field101 (fun l => (lo η l).toNNReal) hl hμ])
      (fun μ hμ => by simp [mem_window_eq_zero hμ, sum_mem_smul_windowInd (fun l => (lo η l).toNNReal) hμ]) μ
    refine parts.trans_le (Finset.sum_le_sum fun l mem => ?_)
    by_cases hμ : μ ∈ window η l
    · obtain ⟨-, zeroLt6, ltOneDiv, field51, -⟩ := h.par l mem
      have top := hl l mem
      obtain ⟨low, high⟩ := hμ
      rw [Real.coe_toNNReal (lo η l) (mul_nonneg (by linarith) (by linarith))]
      refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (NNReal.coe_nonneg _)
      all_goals
        rw [upperEnd] at top high
        rw [lo] at low ⊢
        have : η * l ≤ η * lam := mul_le_mul_of_nonneg_left (by nlinarith) zeroLt6.le
        nlinarith
    · simp [windowInd, hμ]

end CoreLib.JetTheory
